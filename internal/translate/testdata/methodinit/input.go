package methodinit

// R has a method init, which is not the init function of the package.
type R struct{ n int }

//lean:requires r != nil
//lean:ensures r.n == 1
func (r *R) init() { r.n = 1 }

//lean:requires r != nil
//lean:ensures r.n == 1
func Use(r *R) { r.init() }
