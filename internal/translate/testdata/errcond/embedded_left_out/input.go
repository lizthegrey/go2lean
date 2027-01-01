package errcond

type w struct {
	error
	n int
}

//lean:requires err != nil
func Text(err error) string { return err.Error() }

func Left() error { c := make(chan int, 1); c <- 1; <-c; return &w{nil, 1} }
