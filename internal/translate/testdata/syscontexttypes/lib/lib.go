// Package lib has the type context.Context in its types.
package lib

import "context"

// S has a context.
type S struct{ Ctx context.Context }

// C is another name for it.
type C = context.Context
