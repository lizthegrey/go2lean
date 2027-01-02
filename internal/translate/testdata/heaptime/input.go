package heaptime

import "time"

// Issue #1850: a time.Time, a time.Duration, a time.Month and a time.Weekday in a node are
// plain values.

// Entry is a node with the time of its end.
//
//lean:heap
type Entry struct {
	Key    int
	At     time.Time
	TTL    time.Duration
	Day    time.Weekday
	Month  time.Month
	Stamps []time.Time
	ByKey  map[int]time.Time
	Next   *Entry
}

//lean:ensures result != nil && result.Key == k && result.TTL == ttl
func New(k int, now time.Time, ttl time.Duration) *Entry {
	return &Entry{Key: k, At: now.Add(ttl), TTL: ttl, Day: now.Weekday(), ByKey: map[int]time.Time{}}
}

// Renew writes the time through one name, and reads it through another one.
//
//lean:requires e != nil && f != nil && len(f.Stamps) < 100
func Renew(e, f *Entry, now time.Time) bool {
	before := e.At
	e.At = now
	f.Stamps = append(f.Stamps, before)
	return f.At.Equal(now)
}

//lean:requires e != nil
//lean:ensures result == (e.Next == nil)
func Last(e *Entry) bool { return e.Next == nil }

func Zero() bool { return (&Entry{}).At.IsZero() }

//lean:requires e != nil
func Old(e *Entry, now time.Time) bool { return e.At.Before(now) || e.TTL == 0 }

//lean:requires n >= 0 && n < 100
func Ticks(n int) int64 {
	e := New(n, time.Unix(int64(n), 0).UTC(), time.Second)
	g := e
	g.At = time.Unix(77, 0).UTC()
	return e.At.Unix()
}
