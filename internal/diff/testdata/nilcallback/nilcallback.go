// Package nilcallback calls functions with nil for a callback that they wrap in a method value
// (issue #1935), as lru.New of golang-lru does.
package nilcallback

import "errors"

type cache struct {
	size  int
	gone  []int
	after func(int)
}

func (c *cache) drop(k int) { c.gone = append(c.gone, k) }

// with has the callback in the middle, and a name that its branch hides.
func with(size int, after func(int), first int) (c *cache, err error) {
	if size <= 0 {
		return nil, errors.New("no size")
	}
	c = &cache{size: size}
	if after != nil {
		size := 100
		c.gone = make([]int, 0, size)
		after = c.drop
	}
	c.after = after
	c.size += size*10 + first
	if nil != after {
		c.size = -1
	}
	return c, err
}

// Size tells how large the cache is, and that it has no callback.
//
//lean:ensures size > 0 || result == 0
func Size(size, first int) int {
	c, err := with(size, nil, first)
	if err != nil {
		return 0
	}
	if c.after != nil {
		return -2
	}
	return c.size
}

// pick has two callbacks of one type: only the first one can be nil in the copy.
func pick(x int, f, g func(int) int) int {
	t := &tally{}
	if f != nil {
		f = t.add
	}
	if f == nil {
		x++
	}
	if g != nil {
		return g(x)
	}
	return x + t.n
}

type tally struct{ n int }

func (t *tally) add(x int) int { t.n += x; return t.n }

// Pick calls pick twice, over more lines.
//
//lean:ensures result == result
func Pick(x int) int {
	return pick(
		x,
		nil, // no callback
		func(y int) int { return y * 3 },
	) + pick(x, nil, nil)
}
