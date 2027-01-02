module example.com/syscontexttool

go 1.24

require (
	example.com/gone v0.0.0
	example.com/mid v0.0.0
)

replace (
	example.com/mid => ./mid
)
