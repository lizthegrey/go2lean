// The files here change context.Canceled: a module of its own keeps them out of
// the module of go2lean (contextErrChanges).
module example.com/syscontextreject

go 1.24
