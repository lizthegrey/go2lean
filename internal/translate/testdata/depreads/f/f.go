// Package f has an exported method that puts the memory of its argument in a
// //lean:reads field.
package f

type Reader struct {
	in []byte //lean:reads
}

//lean:requires r != nil
//lean:ensures len(r.in) == len(in)
func (r *Reader) Reset(in []byte) { r.in = in }

//lean:requires r != nil
//lean:ensures result == len(r.in)
func (r *Reader) Len() int { return len(r.in) }
