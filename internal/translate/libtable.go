package translate

import (
	"go/types"
	"slices"
	"strings"
)

// Tables of the standard library other than log, flag and rand.Reader that keep code of the
// program (issue #1438). No call that runs this code has a model, but a //lean:trusted
// function can make one, and so can the code that log.Print runs. Its contract does not
// show what the code of the table changes.
const (
	expvarTable library = 1 << (iota + 4) // expvar.Get(n).String: the values of expvar.Publish
	imageTable                            // image.Decode: the functions of image.RegisterFormat
	hashTable                             // crypto.Hash.New: the functions of crypto.RegisterHash
	sqlTable                              // package database/sql: the drivers
	zipTable                              // package archive/zip: the compressors
	httpClient                            // http.Get: http.DefaultClient and http.DefaultTransport
	httpMux                               // the ServeHTTP of a http.ServeMux: the handlers
	rpcTable                              // package net/rpc: the methods of rpc.Register
	resolver                              // package net and what dials with it: net.DefaultResolver
	allTables   = expvarTable | imageTable | hashTable | sqlTable | zipTable | httpClient | httpMux | rpcTable | resolver
)

// tableRegistrars are the functions that put code in a table.
var tableRegistrars = map[string]library{
	"expvar.Publish": expvarTable, "(*expvar.Map).Set": expvarTable,
	"image.RegisterFormat":  imageTable,
	"crypto.RegisterHash":   hashTable,
	"database/sql.Register": sqlTable, "database/sql.OpenDB": sqlTable,
	"archive/zip.RegisterCompressor": zipTable, "archive/zip.RegisterDecompressor": zipTable,
	"(*archive/zip.Writer).RegisterCompressor": zipTable, "(*archive/zip.Reader).RegisterDecompressor": zipTable,
	"(*net/http.Transport).RegisterProtocol": httpClient,
	"net/http.Handle":                        httpMux, "net/http.HandleFunc": httpMux,
	"net/rpc.Register": rpcTable, "net/rpc.RegisterName": rpcTable,
	"(*net/rpc.Server).Register": rpcTable, "(*net/rpc.Server).RegisterName": rpcTable,
	"(*net/http.ServeMux).Handle": httpMux, "(*net/http.ServeMux).HandleFunc": httpMux,
}

// tableCalls are the methods that the library calls on the values of a table, and on the
// values that the code of the table gives it, such as a driver.Conn. It calls only the handler
// that it got (http.Handle).
var tableCalls = map[library][]string{
	expvarTable: {"String", "MarshalJSON", "MarshalText"},
	hashTable:   {"Write", "Sum", "Reset", "Size", "BlockSize"},
	sqlTable:    {anyMethod},
	zipTable:    {"Read", "Write", "Close"},
	httpClient:  {anyMethod}, // such as a net.Conn of DialContext
	rpcTable:    {anyMethod},
	resolver:    {anyMethod},
}

// tableRuns gives the tables whose code a call of the function fn of the library can run.
func tableRuns(fn *types.Func) library {
	if fn.Pkg() == nil || tableRegistrars[fn.FullName()] != 0 {
		return 0
	}
	recv := ""
	if r := fn.Signature().Recv(); r != nil {
		if types.IsInterface(r.Type()) {
			return tableRunsMethod(fn)
		}
		recv = types.TypeString(r.Type(), func(*types.Package) string { return "" })
	}
	switch path := fn.Pkg().Path(); {
	case path == "expvar" && (slices.Contains([]string{"Get", "Do", "Handler"}, fn.Name()) || fn.Name() == "String" && recv != "*Int" && recv != "*Float"):
		return expvarTable
	case path == "image" && strings.HasPrefix(fn.Name(), "Decode"):
		return imageTable
	case path == "crypto" && recv == "Hash" && fn.Name() == "New", slices.Contains([]string{"crypto/rsa", "crypto/x509"}, path):
		return hashTable
	case path == "crypto/tls":
		return hashTable | resolver
	case path == "database/sql":
		return sqlTable | resolver
	case path == "net" && dials(fn.Name()), path == "net/smtp", path == "net/textproto", path == "net/rpc/jsonrpc", path == "log/syslog":
		return resolver
	case path == "net/rpc":
		return rpcTable | resolver
	case path == "archive/zip":
		return zipTable
	case path == "net/http" && (recv == "*Client" || recv == "*Transport" || recv == "" && slices.Contains([]string{"Get", "Head", "Post", "PostForm"}, fn.Name())), path == "net/http/httputil":
		return httpClient | resolver
	case path == "net/http" && slices.Contains([]string{"ServeHTTP", "Serve", "ServeTLS", "ListenAndServe", "ListenAndServeTLS"}, fn.Name()),
		path == "net/http/httptest" && slices.Contains([]string{"NewServer", "NewTLSServer", "NewUnstartedServer"}, fn.Name()):
		// ServeHTTP also of a type that has a ServeMux, such as a http.HandlerFunc
		if strings.HasPrefix(fn.Name(), "Listen") {
			return httpMux | resolver
		}
		return httpMux
	}
	return 0
}

// dials tells if a function or a method of package net with this name can ask a resolver.
func dials(name string) bool {
	return slices.ContainsFunc([]string{"Dial", "Listen", "Lookup", "Resolve"}, func(s string) bool { return strings.HasPrefix(name, s) })
}

// tableRunsMethod is tableRuns for a method of an interface, of any package: the value can be
// one of the library, such as a *http.ServeMux in a http.Handler or a *sql.DB in an interface
// of the program.
func tableRunsMethod(fn *types.Func) (lib library) {
	tys := sigKey(fn.Signature())
	if strings.Contains(tys, "database/sql.") {
		lib |= sqlTable
	}
	if dials(fn.Name()) {
		lib |= resolver
	}
	switch fn.Name() {
	case "ServeHTTP":
		lib |= httpMux
	case "RoundTrip", "Do", "Get", "Head", "Post", "PostForm":
		if strings.Contains(tys, "net/http.") {
			lib |= httpClient | resolver
		}
	case "String":
		lib |= expvarTable
	case "Sign", "Decrypt":
		lib |= hashTable
	case "Ping", "Close":
		lib |= sqlTable
	case "Open", "Create", "CreateHeader", "CreateRaw":
		lib |= zipTable
	case "Call", "Go":
		lib |= rpcTable
	}
	return lib
}

// tableOf gives the table that the variable or the type o of net or net/http is. A ServeMux is no
// table here: each handler in it comes from a call of tableRegistrars.
func tableOf(o types.Object) library {
	if o.Pkg() == nil {
		return 0
	}
	switch path := o.Pkg().Path(); {
	case path == "net/http" && slices.Contains([]string{"DefaultClient", "DefaultTransport", "Client", "Transport"}, o.Name()):
		return httpClient
	case path == "net" && (o.Name() == "DefaultResolver" || o.Name() == "Resolver"):
		return resolver
	}
	return 0
}
