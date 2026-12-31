using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Gauge;

internal sealed class FaddeevSkyrmeHopfSpectralGapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Gauge/FaddeevSkyrmeHopfSpectralGap.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Algebraic Bogoliubov 2x2 block eigenvalues, scalar level crossing at kappa = 17/2, threshold lower branch 30 - 2 sqrt(57), and critical quartic minimum 13/288.",
        H("Exact 2x2 Bogoliubov block spectrum and quartic completing-square certificate"),
        Blocks(
            Paragraph(Text("Starting from the explicit algebraic 2x2 real symmetric Bogoliubov model blocks M_tilde(J, k; kappa), self-paired scalar branch 8(j(j + 1) - 2), conformal scalar branch 4 kappa - 2, and quartic functional C_4(alpha, beta, qPerp) associated with Hopf-soliton stability on S3 (taken here as algebraic model definitions indexed by doubled half-integers n = 2j and l = 2k with coupling kappa), we formalize the exact eigenvalue, spectral comparison, scalar crossing, and completing-square bounds.")),
            DefNode("spinCasimir", "Quadratic spin Casimir",
                "For doubled spin n = 2j, spinCasimir n equals (n/2)(n/2 + 1)."),
            DefNode("bogoliubovHalfTrace", "Half-trace of a paired Bogoliubov block",
                "For doubled indices n, l and real coupling kappa, bogoliubovHalfTrace n l kappa equals (1 + kappa) J - 2 + kappa k^2 with J = spinCasimir n and k = l/2."),
            DefNode("bogoliubovRadicand", "Discriminant radicand of a paired Bogoliubov block",
                "For doubled indices n, l and real coupling kappa, bogoliubovRadicand n l kappa equals kappa^2 (J - k^2)^2 + 4 (1 - kappa) k^2."),
            DefNode("bogoliubovMatrix", "Normalized 2x2 real symmetric Bogoliubov model block",
                "The explicit 2x2 real symmetric matrix with diagonal entries d0 + (kappa - 2) k and d0 - (kappa - 2) k (where d0 = bogoliubovHalfTrace n l kappa) and off-diagonal entry -kappa sqrt((J - k^2)^2 - k^2)."),
            DefNode("bogoliubovDet", "Determinant polynomial of a paired Bogoliubov block",
                "The difference bogoliubovHalfTrace^2 - bogoliubovRadicand."),
            DefNode("bogoliubovLower", "Lower spectral branch of the scaled 8 M_tilde block",
                "The algebraic branch 8 (T - sqrt(R)), which equals the lower eigenvalue of 8 bogoliubovMatrix n l kappa on the exact reality domain l != n + 1."),
            DefNode("bogoliubovUpper", "Upper spectral branch of the scaled 8 M_tilde block",
                "The algebraic branch 8 (T + sqrt(R)), which equals the upper eigenvalue of 8 bogoliubovMatrix n l kappa on the exact reality domain l != n + 1."),
            DefNode("selfPairedSdiffEig", "Self-paired scalar model branch",
                "The coupling-independent scalar formula 8 (j(j + 1) - 2) for natural j."),
            DefNode("conformalDilationEig", "Conformal scalar model branch",
                "The linear scalar formula 4 kappa - 2 for real coupling kappa."),
            DefNode("criticalQuarticEnergy", "Normalized critical quartic energy functional",
                "The explicit algebraic functional 7/12 - alpha/3 - beta/8 + alpha^2/16 + beta^2/24 + qPerp."),
            ThmNode("bogoliubovDet_eq_quadratic", "Exact quadratic determinant factorization in kappa",
                "For all n, l and real kappa, bogoliubovDet n l kappa equals 4 J k^2 kappa^2 + 2 J (J - 2 + k^2) kappa + (J - 2 - 2k)(J - 2 + 2k)."),
            ThmNode("bogoliubovMatrix_trace_det", "Symmetry, trace, determinant, and scaled Vieta identities for the 2x2 block",
                "For every l != n + 1 and every real kappa, bogoliubovMatrix n l kappa is symmetric with trace 2 bogoliubovHalfTrace n l kappa, determinant bogoliubovDet n l kappa, eigenvalue sum 8 trace, and eigenvalue product 64 det."),
            ThmNode("bogoliubovLower_pos", "Strict positivity and positive definiteness of every block with n >= 3 and l + 2 <= n",
                "For every n >= 3, l + 2 <= n and kappa >= 0, bogoliubovLower n l kappa > 0 and the quadratic form of 8 bogoliubovMatrix n l kappa is strictly positive on every nonzero vector in R^2."),
            ThmNode("paired_mode_gt_spectral_gap", "All paired lower branches exceed the conformal branch 4 kappa - 2",
                "For every l >= 1, l + 2 <= n and kappa >= 0, bogoliubovLower n l kappa strictly exceeds conformalDilationEig kappa = 4 kappa - 2 (and hence also min(selfPairedSdiffEig 2, conformalDilationEig kappa))."),
            ThmNode("nine_fold_level_crossing", "Exact scalar level crossing at kappa = 17/2",
                "The scalar value selfPairedSdiffEig 2 equals 32, every j >= 2 satisfies selfPairedSdiffEig j >= 32, and conformalDilationEig kappa equals selfPairedSdiffEig 2 if and only if kappa = 17/2."),
            ThmNode("threshold_first_positive_eigenvalue", "Exact first paired lower-branch eigenvalue at kappa = 1/2 and sharp n >= 4 lower bound",
                "At kappa = 1/2, bogoliubovLower 3 1 (1/2) = 30 - 2 sqrt(57) > 0, bogoliubovLower 4 0 (1/2) = 32, and bogoliubovLower n l (1/2) >= 32 for every n >= 4 and every natural l."),
            ThmNode("hopf_quartic_completing_square_certificate", "Exact quartic completing-square certificate and benchmark ratios",
                "For all real alpha, beta, qPerp, criticalQuarticEnergy alpha beta qPerp = 13/288 + (1/16)(alpha - 8/3)^2 + (1/24)(beta - 3/2)^2 + qPerp. For qPerp >= 0, the minimum is 13/288 attained uniquely at (8/3, 3/2, 0), giving exact benchmark-to-minimum ratios criticalQuarticEnergy 3 1 0 / criticalQuarticEnergy (8/3) (3/2) 0 = 18/13 and criticalQuarticEnergy 3 (3/2) 0 / criticalQuarticEnergy (8/3) (3/2) 0 = 15/13."))));

    private static DocumentBlock DefNode(string name, string title, string prose) => Describe.Lean(
        DescribeId.Create("faddeev-skyrme-hopf-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
        AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock ThmNode(string name, string title, string prose) => Describe.Lean(
        DescribeId.Create("faddeev-skyrme-hopf-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
        AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
