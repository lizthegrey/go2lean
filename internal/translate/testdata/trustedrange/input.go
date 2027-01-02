// Package trustedrange has //lean:trusted functions that write a slice, with a
// range over a part of another one.
package trustedrange

type decoder struct {
	tok []uint32
	out []byte
	arr [8]uint32
}

//lean:trusted
//lean:requires c != nil && 0 <= k && k <= end && end <= len(c.tok) && end-k <= len(c.out)
//lean:ensures c != nil && len(c.tok) == old(len(c.tok)) && len(c.out) == old(len(c.out))
//lean:ensures forall i :: 0 <= i && i < len(c.tok) ==> c.tok[i] == old(c.tok[i])
func (c *decoder) exec(k, end int) {
	for i, t := range c.tok[k:end] {
		c.out[i] = byte(t)
	}
}

//lean:trusted
//lean:requires c != nil
//lean:ensures c != nil && len(c.tok) == old(len(c.tok)) && len(c.out) == old(len(c.out))
//lean:ensures forall i :: 0 <= i && i < len(c.tok) ==> c.tok[i] == old(c.tok[i])
func (c *decoder) shift() {
	for i, t := range c.arr[1:] {
		c.arr[i] = t
	}
}

//lean:requires c != nil && len(c.tok) == 4 && len(c.out) == 4
//lean:ensures result == old(c.tok[3]) && len(c.out) == 4
func Run(c *decoder) uint32 {
	c.exec(1, 3)
	c.shift()
	return c.tok[3]
}
