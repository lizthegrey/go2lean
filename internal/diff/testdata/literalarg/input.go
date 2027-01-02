package literalarg

type pair struct{ x, y int }

func change(a, b *pair, want int) {
	a.x++
	if a.x+b.y != want || b.x != 3 {
		panic(1)
	}
}

//lean:system
func FreshOK() {
	change(&pair{y: 7, x: 3}, &pair{3, 7}, 11)
}

func send(p *pair, done chan int) {
	p.y++
	done <- p.x + p.y
}

//lean:system
func SpawnOK() {
	done := make(chan int)
	go send(&pair{x: 4}, done)
	got := <-done
	if got != 5 {
		panic(1)
	}
}

// The unused pointer field takes one slot in a struct. Neither the
// following field nor the argument after the struct may shift (#1487).
type outer struct {
	unused *pair
	x, y   int
}

func verify(p *outer, n int) {
	if p.x == 3 && n == 7 {
		panic(1)
	}
}

func forward(p *outer) { verify(p, 7) }

//lean:system
func ForwardPanic() { forward(&outer{x: 3}) }
