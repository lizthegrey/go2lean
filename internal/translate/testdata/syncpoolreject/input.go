package syncpoolreject

import (
	"bytes"
	"io"
	"log"
	"log/slog"
	"runtime/trace"
	"slices"
	"sync"
)

// A table from a sync.Pool is an error if a Put of the package can give the pool
// memory that something else uses. Each pool here has one such Put.

var poolParam, poolAfter, poolTwice, poolPost, poolLoop, poolRange, poolGlobal, poolKept, poolSlice, poolCallee, poolResult, poolLiteral, poolNil, poolGoto, poolName, poolInner sync.Pool

func putParam(t *[8]int) { poolParam.Put(t) }

//lean:ensures true
func GetParam() bool {
	_, ok := poolParam.Get().(*[8]int)
	return ok
}

func putAfter() {
	t := new([8]int)
	poolAfter.Put(t)
	t[0] = 1
}

//lean:ensures true
func GetAfter() bool {
	_, ok := poolAfter.Get().(*[8]int)
	return ok
}

func putTwice(b bool) {
	t := new([8]int)
	if b {
		poolTwice.Put(t)
	}
	poolTwice.Put(t)
}

//lean:ensures true
func GetTwice() bool {
	_, ok := poolTwice.Get().(*[8]int)
	return ok
}

func putPost() {
	for t, i := new([8]int), 0; i < 2; poolPost.Put(t) {
		i++
	}
}

//lean:ensures true
func GetPost() bool {
	_, ok := poolPost.Get().(*[8]int)
	return ok
}

func putLoop() {
	t := new([8]int)
	for i := 0; i < 2; i++ {
		poolLoop.Put(t)
	}
}

//lean:ensures true
func GetLoop() bool {
	_, ok := poolLoop.Get().(*[8]int)
	return ok
}

func putRange(ts []*[8]int) {
	t := new([8]int)
	for _, t = range ts {
	}
	poolRange.Put(t)
}

//lean:ensures true
func GetRange() bool {
	_, ok := poolRange.Get().(*[8]int)
	return ok
}

var global [8]int

func putGlobal() { poolGlobal.Put(&global) }

//lean:ensures true
func GetGlobal() bool {
	_, ok := poolGlobal.Get().(*[8]int)
	return ok
}

var kept *[8]int

func putKept() {
	t := new([8]int)
	kept = t
	poolKept.Put(t)
}

//lean:ensures true
func GetKept() bool {
	_, ok := poolKept.Get().(*[8]int)
	return ok
}

var slice []int

func putSlice() {
	t := new([8]int)
	slice = t[2:]
	poolSlice.Put(t)
}

//lean:ensures true
func GetSlice() bool {
	_, ok := poolSlice.Get().(*[8]int)
	return ok
}

func keep(s []int) { slice = s }

func putCallee() {
	t := new([8]int)
	keep(t[:])
	poolCallee.Put(t)
}

//lean:ensures true
func GetCallee() bool {
	_, ok := poolCallee.Get().(*[8]int)
	return ok
}

func putResult() []int {
	t := new([8]int)
	defer poolResult.Put(t)
	return t[:]
}

//lean:ensures true
func GetResult() bool {
	_, ok := poolResult.Get().(*[8]int)
	return ok
}

func putLiteral() func() {
	t := new([8]int)
	poolLiteral.Put(t)
	return func() { t[0] = 1 }
}

//lean:ensures true
func GetLiteral() bool {
	_, ok := poolLiteral.Get().(*[8]int)
	return ok
}

func putNil() {
	t, _ := poolNil.Get().(*[8]int)
	poolNil.Put(t)
}

//lean:ensures true
func GetNil() bool {
	_, ok := poolNil.Get().(*[8]int)
	return ok
}

func putGoto(n int) {
	t := new([8]int)
again:
	poolGoto.Put(t)
	if n--; n > 0 {
		goto again
	}
}

//lean:ensures true
func GetGoto() bool {
	_, ok := poolGoto.Get().(*[8]int)
	return ok
}

func putName() *sync.Pool { return &poolName }

//lean:ensures true
func GetName() bool {
	_, ok := poolName.Get().(*[8]int)
	return ok
}

type inner struct{ s []int }

func putInner() { poolInner.Put(&inner{slice}) }

//lean:ensures true
func GetInner() bool {
	_, ok := poolInner.Get().(*[8]int)
	return ok
}

// Shared is a pool that another package can use.
var Shared sync.Pool

//lean:ensures true
func GetShared() bool {
	_, ok := Shared.Get().(*[8]int)
	return ok
}

var made = sync.Pool{New: func() any { return new([8]int) }}

//lean:ensures true
func GetMade() bool {
	_, ok := made.Get().(*[8]int)
	return ok
}

var good sync.Pool

//lean:ensures true
func OneResult() int { return good.Get().(*[8]int)[0] }

var pairs [2]sync.Pool

//lean:requires 0 <= i && i < 2
//lean:ensures true
func AnyIndex(i int) bool {
	_, ok := pairs[i].Get().(*[8]int)
	return ok
}

var count int

// counted does more than give a table.
func counted(p *sync.Pool) *[8]int {
	count++
	if t, ok := p.Get().(*[8]int); ok {
		return t
	}
	return new([8]int)
}

//lean:ensures true
func Counted() int {
	t := counted(&good)
	return t[0]
}

// again calls itself.
func again(p *sync.Pool) *[8]int {
	t := again(&good)
	return t
}

//lean:ensures true
func Again() int {
	t := again(&good)
	return t[0]
}

var takenPool sync.Pool

func putTaken() {
	t := new([8]int)
	keep(t[:])
	takenPool.Put(t)
}

// taken is trusted, so go2lean does not translate the Get.
//
//lean:trusted
func taken() *[8]int {
	t, _ := takenPool.Get().(*[8]int)
	return t
}

//lean:ensures true
func Taken() bool { return taken() == nil }

// A table of another pool: Keep has a second name for it.

var poolOther, poolOtherGetter sync.Pool

type holder struct {
	s []byte
	p *cell
}

func Keep(h *holder) {
	t := new([4]byte)
	h.s = t[:]
	Shared.Put(t)
}

func Move() {
	t, ok := Shared.Get().(*[4]byte)
	if !ok {
		t = new([4]byte)
	}
	poolOther.Put(t)
}

// Go returns 9 after Keep(h) and Move().
//
//lean:requires h != nil && len(h.s) == 4
//lean:ensures result == 2
func Other(h *holder) byte {
	u, ok := poolOther.Get().(*[4]byte)
	if !ok {
		u = new([4]byte)
	}
	u[0] = 2
	h.s[0] = 9
	r := u[0]
	poolOther.Put(u)
	return r
}

func bytesOf(p *sync.Pool) *[4]byte {
	if t, ok := p.Get().(*[4]byte); ok {
		return t
	}
	return new([4]byte)
}

func moveGetter() {
	t := bytesOf(&Shared)
	poolOtherGetter.Put(t)
}

//lean:ensures true
func GetOtherGetter() bool {
	_, ok := poolOtherGetter.Get().(*[4]byte)
	return ok
}

// A pointer method of an element gets its address.

var poolMethod, poolMethodValue sync.Pool

type cell byte

func (c *cell) keep(h *holder) { h.p = c }

func (c *cell) get() *cell { return c }

func Fill(h *holder) {
	t, ok := poolMethod.Get().(*[4]cell)
	if !ok {
		t = new([4]cell)
	}
	t[0].keep(h)
	poolMethod.Put(t)
}

// Go returns 9 after Fill(h).
//
//lean:requires h != nil && h.p != nil
//lean:ensures result == 2
func Method(h *holder) cell {
	u, ok := poolMethod.Get().(*[4]cell)
	if !ok {
		u = new([4]cell)
	}
	u[0] = 2
	*h.p = 9
	r := u[0]
	poolMethod.Put(u)
	return r
}

func putMethodValue() func() *cell {
	t := new([4]cell)
	defer poolMethodValue.Put(t)
	return (*t)[1].get
}

//lean:ensures true
func GetMethodValue() bool {
	_, ok := poolMethodValue.Get().(*[4]cell)
	return ok
}

// A function that gets the table can keep it in a function literal that only
// reads it.

var poolFunc, poolFuncTwo, poolGo sync.Pool

type hook struct{ f func() byte }

func hold(h *hook, s []byte) { h.f = func() byte { return s[0] } }

func FillFunc(h *hook) {
	t, ok := poolFunc.Get().(*[4]byte)
	if !ok {
		t = new([4]byte)
	}
	hold(h, t[:])
	poolFunc.Put(t)
}

// Go returns false after FillFunc(h).
//
//lean:requires h != nil && h.f != nil && returns(h.f())
//lean:ensures result == true
func Func(h *hook) bool {
	if h == nil || h.f == nil {
		return true
	}
	a := h.f()
	u, ok := poolFunc.Get().(*[4]byte)
	if !ok {
		u = new([4]byte)
	}
	u[0] = a + 1
	b := h.f()
	poolFunc.Put(u)
	return a == b
}

func holdPart(h *hook, s []byte) {
	part := s[1:]
	hold(h, part)
}

func fillFuncTwo(h *hook) {
	t := new([4]byte)
	defer poolFuncTwo.Put(t)
	holdPart(h, t[:])
}

//lean:ensures true
func GetFuncTwo() bool {
	_, ok := poolFuncTwo.Get().(*[4]byte)
	return ok
}

func send(c chan<- byte, s []byte) { c <- s[0] }

func sendLater(c chan<- byte, s []byte) { go send(c, s) }

func fillGo(c chan<- byte) {
	t := new([4]byte)
	sendLater(c, t[:])
	poolGo.Put(t)
}

//lean:ensures true
func GetGo() bool {
	_, ok := poolGo.Get().(*[4]byte)
	return ok
}

// The other rules for a Put.

var poolElse, poolDefer, poolSame, poolLabel, poolGives, poolHidden, poolAliased sync.Pool

func putElse() {
	if t, ok := poolElse.Get().(*[8]int); ok {
		t[0] = 1
	} else {
		poolElse.Put(t)
	}
}

//lean:ensures true
func GetElse() bool {
	_, ok := poolElse.Get().(*[8]int)
	return ok
}

func putDefer() {
	t := new([8]int)
	defer clear(t[:])
	poolDefer.Put(t)
}

//lean:ensures true
func GetDefer() bool {
	_, ok := poolDefer.Get().(*[8]int)
	return ok
}

func same(s []int) []int { return s }

func putSame() {
	t := new([8]int)
	defer poolSame.Put(t)
	same(t[:])
}

//lean:ensures true
func GetSame() bool {
	_, ok := poolSame.Get().(*[8]int)
	return ok
}

func putLabel(n int) {
	t := new([8]int)
	if n > 0 {
	again:
		poolLabel.Put(t)
		if n--; n > 0 {
			goto again
		}
	}
}

//lean:ensures true
func GetLabel() bool {
	_, ok := poolLabel.Get().(*[8]int)
	return ok
}

func gives(p *sync.Pool) { p.Put(kept) }

func putGives() { gives(&poolGives) }

//lean:ensures true
func GetGives() bool {
	_, ok := poolGives.Get().(*[8]int)
	return ok
}

// hidden gives a table of another pool than its parameter.
func hidden(p *sync.Pool) *[8]int {
	if t, ok := Shared.Get().(*[8]int); ok {
		return t
	}
	return new([8]int)
}

func putHidden() {
	t := hidden(&poolHidden)
	poolHidden.Put(t)
}

//lean:ensures true
func GetHidden() bool {
	_, ok := poolHidden.Get().(*[8]int)
	return ok
}

// aliased has a second name for the table.
func aliased(p *sync.Pool) *[8]int {
	t, ok := p.Get().(*[8]int)
	if !ok {
		t = new([8]int)
	}
	u := t
	if u == nil {
		return new([8]int)
	}
	return t
}

func putAliased() {
	t := aliased(&poolAliased)
	poolAliased.Put(t)
}

//lean:ensures true
func GetAliased() bool {
	_, ok := poolAliased.Get().(*[8]int)
	return ok
}

// A value of the library, or a method that the library calls, can have the table
// after its Put.

var poolReader, poolReaderNew, poolRead, poolLog sync.Pool

func keepReader(r *bytes.Reader, s []byte) { r.Reset(s) }

func FillReader(r *bytes.Reader) {
	t, ok := poolReader.Get().(*[4]byte)
	if !ok {
		t = new([4]byte)
	}
	keepReader(r, t[:])
	poolReader.Put(t)
}

//lean:requires r != nil
//lean:ensures result == true
func FReader(r *bytes.Reader) bool {
	if r == nil {
		return true
	}
	p := make([]byte, 1)
	q := make([]byte, 1)
	r.ReadAt(p, 0)
	a := p[0]
	u, ok := poolReader.Get().(*[4]byte)
	if !ok {
		u = new([4]byte)
	}
	u[0] = a + 1
	r.ReadAt(q, 0)
	poolReader.Put(u)
	return a == q[0]
}

type readerHolder struct{ r *bytes.Reader }

func keepNew(h *readerHolder, s []byte) { h.r = bytes.NewReader(s) }

func FillNew(h *readerHolder) {
	t := new([4]byte)
	keepNew(h, t[:])
	poolReaderNew.Put(t)
}

//lean:ensures true
func GetReaderNew() bool {
	_, ok := poolReaderNew.Get().(*[4]byte)
	return ok
}

// keepingReader has the slice after Read, and io.ReadFull calls Read.
type keepingReader struct{ b []byte }

func (k *keepingReader) Read(p []byte) (int, error) {
	k.b = p
	return len(p), nil
}

func fillFrom(k *keepingReader, s []byte) { io.ReadFull(k, s) }

func FillRead(k *keepingReader) {
	t := new([4]byte)
	fillFrom(k, t[:])
	poolRead.Put(t)
}

//lean:ensures true
func GetRead() bool {
	_, ok := poolRead.Get().(*[4]byte)
	return ok
}

// The slog.Handler of the program can keep the values that slog.Info gives it.
func logTable(s []byte) { slog.Info("table", "s", s) }

func FillLog() {
	t := new([4]byte)
	logTable(t[:])
	poolLog.Put(t)
}

//lean:ensures true
func GetLog() bool {
	_, ok := poolLog.Get().(*[4]byte)
	return ok
}

var poolLogger, poolOutput, poolTrace, poolField, poolValues, poolAll sync.Pool

// The writer of a log.Logger is not in the model, and the logger has the table.
type logged struct{ l *log.Logger }

func keepLog(h *logged, s []byte) { h.l = log.New(bytes.NewBuffer(s[:0]), "", 0) }

func InitLogged(h *logged) {
	t, ok := poolLogger.Get().(*[64]byte)
	if !ok {
		t = new([64]byte)
	}
	keepLog(h, t[:])
	poolLogger.Put(t)
}

// Go returns false for the logger of InitLogged.
//
//lean:may_panic
//lean:ensures result == true
func Logged(l *log.Logger) bool {
	u, ok := poolLogger.Get().(*[64]byte)
	if !ok {
		u = new([64]byte)
	}
	u[0] = 1
	l.Print("zzz")
	r := u[0] == 1
	poolLogger.Put(u)
	return r
}

func setOutput(l *log.Logger, s []byte) { l.SetOutput(bytes.NewBuffer(s[:0])) }

func FillOutput(l *log.Logger) {
	t := new([4]byte)
	setOutput(l, t[:])
	poolOutput.Put(t)
}

//lean:ensures true
func GetOutput() bool {
	_, ok := poolOutput.Get().(*[4]byte)
	return ok
}

// The package runtime/trace has the writer, and no argument has it.
func startTrace(s []byte) { trace.Start(bytes.NewBuffer(s[:0])) }

func FillTrace() {
	t := new([4]byte)
	startTrace(t[:])
	poolTrace.Put(t)
}

//lean:ensures true
func GetTrace() bool {
	_, ok := poolTrace.Get().(*[4]byte)
	return ok
}

// resetField calls Reset on the address of the field.
type valueReader struct{ r bytes.Reader }

func resetField(h *valueReader, s []byte) { h.r.Reset(s) }

func FillField(h *valueReader) {
	t := new([4]byte)
	resetField(h, t[:])
	poolField.Put(t)
}

//lean:ensures true
func GetField() bool {
	_, ok := poolField.Get().(*[4]byte)
	return ok
}

// The iterator of slices.Values has the slice.
type iterated struct{ v func(func(byte) bool) }

func keepValues(h *iterated, s []byte) {
	x := s
	h.v = slices.Values(x)
}

func InitIterated(h *iterated) {
	t, ok := poolValues.Get().(*[64]byte)
	if !ok {
		t = new([64]byte)
	}
	keepValues(h, t[:])
	poolValues.Put(t)
}

//lean:trusted
func firstOf(h *iterated) (r byte) {
	h.v(func(x byte) bool { r = x; return false })
	return r
}

// Go returns false after InitIterated(h).
//
//lean:may_panic
//lean:requires h != nil
//lean:ensures result == true
func Iterated(h *iterated) bool {
	u, ok := poolValues.Get().(*[64]byte)
	if !ok {
		u = new([64]byte)
	}
	u[0] = 1
	a := firstOf(h)
	u[0] = 2
	b := firstOf(h)
	poolValues.Put(u)
	return a == b
}

func sendAll(c chan func(func(int, byte) bool), s []byte) { c <- slices.All([]byte(s)) }

func FillAll(c chan func(func(int, byte) bool)) {
	t := new([4]byte)
	sendAll(c, t[:])
	poolAll.Put(t)
}

//lean:ensures true
func GetAll() bool {
	_, ok := poolAll.Get().(*[4]byte)
	return ok
}
