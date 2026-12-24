using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Recurrence;

internal sealed class FlorezMixedFibonacciGcdRefutationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/Recurrence/FlorezMixedFibonacciGcdRefutation";
    private const string Digest =
        "Non-equivalent Lucas and Fibonacci type polynomials can have a degree-two gcd.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/florezhiguitamukherjee2019strongdivisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("A mixed Lucas and Fibonacci polynomial gcd"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("florez-mixed-fibonacci-gcd-claim"),
                DeclarationHandle.Create(Gid + ".claim"),
                H("The proposed answer to question (1)"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "In ℤ[X], each sequence satisfies Gₙ₊₂ = dGₙ₊₁ + gGₙ with nonzero d and g "
                        + "of gcd 1. The Lucas initials obey 2p₁ = p₀d with p₀ a nonzero integer "
                        + "dividing 2 and p₁ nonzero. The gcd of p₀ with each of p₁, d and g is 1. "
                        + "The Fibonacci initials are 0 and 1.")),
                    Paragraph(Text(
                        "For distinct recurrence pairs (d, g) and all positive indices k and m, "
                        + "the proposed answer requires gcd(Lₖ, Fₘ) to be associated to 1 or X."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("florez-mixed-fibonacci-gcd-result"),
                DeclarationHandle.Create(Gid + ".result"),
                H("A common quadratic term"),
                StatementSource.FromAuthor(F.Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take Lucas data (p₀, p₁, d, g) = (2, X, X, 1) and Fibonacci data "
                        + "(0, 1, X, 2). The recurrence pairs differ in g. The polynomial X is "
                        + "irreducible and cannot divide the constant 2, whose constant coefficient "
                        + "is nonzero. Thus gcd(X, 2) = 1 in ℤ[X]. The Lucas coefficient g = 1 "
                        + "is coprime to both p₀ and d.")),
                    Paragraph(Text(
                        "The recurrence gives L₂ = F₃ = X² + 2. This degree-two polynomial divides "
                        + "their gcd. Association to 1 or X would make it divide a nonzero polynomial "
                        + "of degree zero or one, contradicting the degree bound for divisors."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("florez-higuita-mukherjee-mixed-fibonacci-gcd"),
                    ResolutionKind.Refuted))),
        anchors: [
            Anchor.ParseCanonical("mathlib/module/Mathlib.RingTheory.Polynomial.Content"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Tactic.Ring")]));
}
