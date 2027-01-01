package diff

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

func TestHTTPSystems(t *testing.T) {
	lean := needLean(t)
	dir := filepath.Join("testdata", "httpsystems")
	res, err := translate.Dir(dir, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	models, err := systemModels(res, lean)
	if err != nil {
		t.Fatal(err)
	}

	closed := models["ShutdownBeforeListenOK"]
	if len(closed.has) != 1 || !closed.has[sysEnd] {
		t.Errorf("shutdown before listen has model outcomes %q, want only end", closed.names())
	}
	if failed := models["ListenFailurePanic"]; !failed.has[sysPanic] {
		t.Errorf("listen failure has model outcomes %q, want panic reachable", failed.names())
	}
	if concurrent := models["ConcurrentShutdown"]; concurrent.has[sysPanic] {
		t.Errorf("model has a nil listen error: %q", concurrent.names())
	}
	logged := models["LogArguments"]
	if len(logged.has) != 1 || !logged.has[sysEnd] {
		t.Errorf("log argument effects have model outcomes %q, want only end", logged.names())
	}

	reports, err := compareSystems(dir, res, models, 8)
	if err != nil {
		t.Fatal(err)
	}
	if len(reports) != 4 {
		t.Fatalf("compared %d systems, want 4", len(reports))
	}
	for _, report := range reports {
		checkSystem(t, report)
		if want := missingOutcome(report); want != "" {
			t.Errorf("%s: Go did not reach %q, saw %v", report.Name, want, report.Seen)
		}
	}
}
