// Package multiargprint gives all results of a call to the print functions of
// fmt and log that have no format and no writer: nothing reads their text, so
// the model takes the results as one opaque argument (multiarg has the other
// functions, which are rejected).
package multiargprint

import (
	"fmt"
	"log"
	"os"
)

func two() (string, int) { return "a", 1 }

func Print() { fmt.Print(two()) }

func Println() { fmt.Println(two()) }

func LogPrint() { log.Print(two()) }

func Logger() { log.New(os.Stderr, "", 0).Println(two()) }

func Deferred() { defer fmt.Println(two()) }

func Fatal(c bool) {
	if c {
		log.Fatal(two())
	}
	log.Fatalln(two())
}

//lean:may_panic
func Panic(c bool) {
	if c {
		log.Panic(two())
	}
	log.Panicln(two())
}
