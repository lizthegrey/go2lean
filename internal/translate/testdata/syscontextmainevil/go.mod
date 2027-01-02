module example.com/syscontextmainevil

go 1.24

require (
	evil v0.0.0
)

replace (
	evil => ./evil
)
