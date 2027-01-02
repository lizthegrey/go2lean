package sysliteralargreject

type box struct {
	xs []int
	m  map[int]int
}

func write(b *box) {
	b.xs[0]++
	b.m[0]++
}

//lean:system
func Aliases() {
	xs := []int{1}
	m := map[int]int{0: 1}
	write(&box{xs: xs, m: m})
}

//lean:system
func Race() {
	xs := []int{1}
	go write(&box{xs: xs, m: map[int]int{}})
	xs[0]++
}

type pair struct{ x, y int }

func check(_ any, n int) {
	if n == 0 {
		panic(1)
	}
}

func count(p *pair, ns ...int) {
	if len(ns) != 0 {
		panic(1)
	}
}

//lean:system
func Layout() {
	p := &pair{}
	check(p, 0)
	check(&pair{}, 0)
	go count(p, 7, 8)
	go count(&pair{}, 7, 8)
	go func(p *pair, ns ...int) { p.x = len(ns) }(&pair{}, 7, 8)
}
