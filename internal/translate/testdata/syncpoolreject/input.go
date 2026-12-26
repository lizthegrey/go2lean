package syncpoolreject

import "sync"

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
