using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hankel.ContinuousNarayana;

internal sealed class ReferenceWeightsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Hankel/ContinuousNarayana/ReferenceWeights";
    private static readonly LibraryNoteRef Zeng = LibraryNoteRef.Create("D5/L/Algebra/zeng2026continuous");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Explicit leading reference coefficients and edge dominance control the interval defect expansion.",
        H("Reference weights and coefficients for Jacobi tails"),
        Blocks(
            Definition("rho", "Jacobi edge weights",
                "With parameter θ, edge h joins h − 1 and h. The weight is 2/(1 + θ) at h = 1 and h(h + 2θ − 1)/((h + θ − 1)(h + θ)) otherwise, with h cast to a real for this expression. The formula defines a value at natural index zero, which the Jacobi matrices never access as an edge.",
                AssessedProvenance.FromLiterature(Zeng)),
            Definition("tailRho", "Tail weights",
                "The weight at edge h of the tail starting at vertex r is ρ(θ,r + h). Thus its first edge has original index r + 1.",
                AssessedProvenance.FromLiterature(Zeng)),
            Definition("referenceRho", "Reference edge sequence",
                "The reference weight at h is ρ(θ,h) for θ < 1 and one for θ ≥ 1."),
            Theorem("rho_zero_one", "First edge at parameter zero",
                "At θ = 0 the first edge has weight 2."),
            Theorem("rho_zero_add_two", "Later edges at parameter zero",
                "At θ = 0 all edges h = n + 2 for natural n have weight one."),
            Theorem("rho_succ_of_pos", "One rational expression for positive parameter",
                "For θ > 0 and natural n, ρ(θ,n + 1) = (n + 1)(n + 2θ)/((θ + n)(θ + n + 1)), including n = 0.",
                AssessedProvenance.FromLiterature(Zeng)),
            Theorem("rho_pos", "Positive actual edge weights",
                "If θ ≥ 0 and h > 0 then ρ(θ,h) > 0."),
            Theorem("rho_antitone_of_le_one", "Antitonicity up to parameter one",
                "For 0 ≤ θ ≤ 1 the sequence n ↦ ρ(θ,n + 1) is nonincreasing on the naturals, including at both parameter endpoints."),
            Theorem("rho_le_one", "Upper bound above parameter one",
                "For θ ≥ 1 and h > 0 the actual weight ρ(θ,h) is at most one."),
            Theorem("tailRho_pos", "Positive tail edge weights",
                "For θ ≥ 0, any natural shift r and any h > 0, tailRho(θ,r,h) > 0."),
            Theorem("referenceRho_antitone", "Antitonicity of the reference",
                "For θ ≥ 0 the sequence n ↦ referenceRho(θ,n + 1) is nonincreasing on the naturals."),
            Theorem("tailRho_le_referenceRho", "Reference dominance at the same index",
                "For θ ≥ 0, every shift r and every h > 0, tailRho(θ,r,h) ≤ referenceRho(θ,h)."),
            Theorem("tailRho_le_referenceRho_sub", "Reference dominance on a suffix",
                "For θ ≥ 0 and naturals r,u,h with u < h, tailRho(θ,r,h) ≤ referenceRho(θ,h − u). The positive reference index h − u is measured from the suffix start u."),
            Theorem("referenceRho_sub_tailRho_nonneg", "Sign of the scalar defect",
                "For θ ≥ 0 and u < h the defect referenceRho(θ,h − u) − tailRho(θ,r,h) is nonnegative for every natural r."),
            Definition("referenceCoeff", "Explicit reference coefficient table",
                "Write e(n,d) for referenceCoeff at fixed θ. It is zero for d > n. For d ≤ n and θ = 0 it is one at d = 0 or d = n and zero elsewhere, including a single one when n = d = 0. Write rise(θ,j) for the rising factorial θ(θ + 1)⋯(θ + j − 1), with rise(θ,0) = 1, and put A(j) = rise(θ,j)/j!. For d ≤ n and θ < 1 with θ ≠ 0, the definition gives A(d)·A(n − d)/A(n). For d ≤ n and θ ≥ 1 it gives one."),
            Theorem("referenceCoeff_of_gt", "Coefficients outside the degree range",
                "For every real parameter and d > n the table has e(n,d) = 0."),
            Theorem("referenceCoeff_at_zero", "Endpoint coefficients at parameter zero",
                "At θ = 0, e(n,d) is one exactly when d = 0 or d = n and is zero otherwise. At n = 0 this gives the polynomial 1.",
                AssessedProvenance.FromLiterature(Zeng)),
            Theorem("referenceCoeff_of_one_le", "Unit coefficients from parameter one onward",
                "For θ ≥ 1, e(n,d) is one if d ≤ n and zero otherwise."),
            Theorem("referenceCoeff_eq_choose", "Binomial and rising factorial formula",
                "For 0 < θ < 1 and d ≤ n, e(n,d) = binom(n,d)·rise(θ,d)·rise(θ,n − d)/rise(θ,n). This is the coefficient of the Gegenbauer expression in Zeng's Lemma 3.1.",
                AssessedProvenance.FromLiterature(Zeng)),
            Theorem("referenceCoeff_nonneg", "Nonnegative coefficients in every degree",
                "For θ ≥ 0 and all natural n,d the table entry e(n,d) is nonnegative."),
            Theorem("referenceCoeff_const", "Constant coefficient",
                "For θ ≥ 0 and every natural n, e(n,0) = 1."),
            Theorem("referenceCoeff_top", "Degree-n coefficient",
                "For θ ≥ 0 and every natural n, e(n,n) = 1."),
            Definition("referencePolynomial", "Polynomial from the coefficient table",
                "The polynomial P(n) is the sum of e(n,d)·X^d over 0 ≤ d ≤ n. At θ = 0 it is 1 for n = 0 and 1 + X^n for n > 0. At θ ≥ 1 it is the sum of X^d over 0 ≤ d ≤ n."),
            Theorem("coeff_referencePolynomial", "Coefficient extraction at every degree",
                "For every real θ and all natural n,d, the degree-d coefficient of P(n) equals e(n,d)."),
            Theorem("referencePolynomial_zero", "Reference polynomial of length zero",
                "For θ ≥ 0, P(0) = 1."),
            Theorem("referencePolynomial_one", "Reference polynomial of length one",
                "For θ ≥ 0, P(1) = 1 + X."),
            Theorem("referencePolynomial_add_two", "Continuant recurrence in all reference regimes",
                "For θ ≥ 0 and every natural n, P(n + 2) = (1 + X)·P(n + 1) − X·C(referenceRho(θ,n + 1))·P(n). Here C embeds a real scalar as a constant polynomial."),
            Theorem("eq_referencePolynomial_of_recurrence", "Uniqueness of the reference polynomials",
                "For θ ≥ 0, any sequence of real polynomials with initial values 1 and 1 + X that satisfies the reference continuant recurrence at every n equals P at every n."))));

    private static DocumentBlock Definition(string declaration, string title, string statement,
        AssessedProvenance? provenance = null) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Definition, provenance);

    private static DocumentBlock Theorem(string declaration, string title, string statement,
        AssessedProvenance? provenance = null) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Theorem, provenance);

    private static DocumentBlock DescribeDeclaration(string declaration, string title, string statement,
        DescribeRole role, AssessedProvenance? provenance) =>
        Describe.Lean(DescribeId.Create("continuous-narayana-reference-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration), H(title), StatementSource.WithoutFormula(),
            provenance ?? AssessedProvenance.FromRepo(Zeng), Blocks(Paragraph(Text(statement))), role);
}
