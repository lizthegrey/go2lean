// Package input has type switches on the type parameter of a generic struct.
package input

type position interface{ uint16 | int32 }

type seq struct{ pos, n int32 }

type table[T position] struct {
	hash, chain [16]T
	start       int
	runs        int
}

//go:noescape
func next16(src *byte, hash, chain *[16]uint16, seqs *seq, si, room int) (size, searched int)

//go:noescape
func next32(src *byte, hash, chain *[16]int32, seqs *seq, si, room int) (size, searched int)

//lean:trusted
//lean:requires hash != nil && chain != nil && 0 <= si && si < len(src) && 1 <= len(seqs) && len(seqs) <= 64 && room == len(seqs)*8
//lean:ensures hash != nil && chain != nil && hash[0] == 7 && len(seqs) == len(old(seqs)) && len(src) == len(old(src))
//lean:ensures 0 <= size && size <= room && si <= searched && searched < len(src)
func search16(src []byte, hash, chain *[16]uint16, seqs []seq, si, room int) (size, searched int) {
	size, searched = next16(&src[0], hash, chain, &seqs[0], si, room)
	return
}

//lean:trusted
//lean:requires hash != nil && chain != nil && 0 <= si && si < len(src) && 1 <= len(seqs) && len(seqs) <= 64 && room == len(seqs)*8
//lean:ensures hash != nil && chain != nil && hash[0] == 7 && len(seqs) == len(old(seqs)) && len(src) == len(old(src))
//lean:ensures 0 <= size && size <= room && si <= searched && searched < len(src)
func search32(src []byte, hash, chain *[16]int32, seqs []seq, si, room int) (size, searched int) {
	size, searched = next32(&src[0], hash, chain, &seqs[0], si, room)
	return
}

// next calls the assembly for its type. It writes hash and chain only.
//
//lean:requires t != nil && 0 <= si && si < len(src) && 1 <= len(seqs) && len(seqs) <= 64
//lean:ensures t != nil && int(t.hash[0]) == 7 && t.start == old(t.start) && len(seqs) == len(old(seqs))
//lean:ensures 0 <= result0 && result0 <= len(seqs) && si < result1 && result1 <= len(src) && len(src) == len(old(src))
func (t *table[T]) next(src []byte, seqs []seq, si int) (int, int) {
	var size, searched int
	switch t := any(t).(type) {
	case *table[uint16]:
		size, searched = search16(src, &t.hash, &t.chain, seqs, si, len(seqs)*8)
	case *table[int32]:
		size, searched = search32(src, &t.hash, &t.chain, seqs, si, len(seqs)*8)
	}
	return size / 8, searched + 1
}

// longer and compress reach the switch, so they need the instance too.
//
//lean:requires t != nil && 0 <= si && len(seqs) == 1
//lean:ensures t != nil && t.start == old(t.start) && si <= result && len(seqs) == 1
func (t *table[T]) longer(src []byte, seqs []seq, si int) int {
	if si >= len(src) {
		return si
	}
	_, si = t.next(src, seqs, si)
	return si
}

// compress goes on after a panic. start is as it was; runs is lost.
//
//lean:requires t != nil && t.start == 0
//lean:ensures t != nil && t.start == 0
func compress[T position](t *table[T], src []byte, si int) (n int, err error) {
	defer recoverBlock(&err)
	var seqs [1]seq
	t.runs++
	if src[si] == 0 {
		return 0, nil
	}
	return t.longer(src, seqs[:], si), nil
}

type failed struct{}

func (failed) Error() string { return "failed" }

//lean:requires err != nil
//lean:ensures err != nil
func recoverBlock(err *error) {
	if recover() != nil {
		*err = failed{}
	}
}

// size does not reach the switch.
//
//lean:requires t != nil
func (t *table[T]) size() int { return len(t.hash) }

// width reads only, and its cases have other names, a default and no variable.
//
//lean:requires t != nil
//lean:ensures result == 2 && wide(t) == 0 || result == 4 && wide(t) == 1
func (t *table[T]) width() int {
	n := 0
	switch any(t).(type) {
	case *table[int32]:
		n = 4
	default:
		n = 2
	}
	return n
}

// wide is 1 for int32.
//
//lean:def if GoInteger.toGoInt (GoInteger.ofGoInt 65536 : T) = 65536 then 1 else 0
func wide[T position](t *table[T]) int { return 0 }

// both writes a field in each case, in nested code, and after the switch.
//
//lean:requires t != nil && 0 <= k && k < 16 && t.runs < 100 && t.runs >= 0 && len(t.chain) == 16
//lean:ensures t != nil && t.runs == old(t.runs)+3 && t.start == (old(t).start)
//lean:ensures (wide(old(t)) == 0 ==> int(t.chain[k]) == 5) && (wide(old(t)) == 1 ==> int(t.chain[k]) == 6)
func (t *table[T]) both(k int) {
	t.runs++
	switch u := any(t).(type) {
	case *table[uint16]:
		if k >= 0 {
			u.chain[k] = 5
			u.runs++
		}
	case *table[int32]:
		u.chain[k] = 6
		u.runs += 1
	}
	t.runs++
}

// Small and Large have a type, so Lean finds the instance.
//
//lean:requires t != nil && t.start == 0 && 0 <= si && si < len(src)
func Small(t *table[uint16], src []byte, si int) (int, error) { return compress(t, src, si) }

//lean:requires t != nil
//lean:ensures result == 4
func Large(t *table[int32]) int { return t.width() }
