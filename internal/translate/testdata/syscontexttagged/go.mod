module example.com/syscontexttagged

go 1.24

require (
	example.com/mid v0.0.0
	example.com/next v0.0.0
	example.com/other v0.0.0
)

replace (
	example.com/mid => ./mid
	example.com/next => ./next
	example.com/other => ./other
)
