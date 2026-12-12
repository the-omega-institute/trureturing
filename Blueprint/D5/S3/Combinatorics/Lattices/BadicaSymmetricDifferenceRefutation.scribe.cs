using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Lattices;

internal sealed class BadicaSymmetricDifferenceRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/badica2026jaccardlattices");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every admissible complement choice on one six-element lattice violates the symmetric-difference Jaccard triangle inequality.",
        H("The symmetric-difference Jaccard triangle inequality can fail"),
        Blocks(
            Describe.Lean(DescribeId.Create("badica-section-eight-item-three-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The published question and the existential-choice extension"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Section 8, item 3, of arXiv:2608.18194v1 asks whether the symmetric-difference "
                        + "metric of Section 5 remains valid on arbitrary lattices without the original "
                        + "structural assumptions. A triangle failure in a sectionally complemented "
                        + "nondistributive lattice suffices to refute that extension.")),
                    Paragraph(Text(
                        "Equation (41) uses an upper bound U of A and B. A complement of B in [⊥, U] "
                        + "lies below U, meets B at ⊥ and joins B to U. The difference A ∖ B is the "
                        + "meet of A with that complement. The symmetric difference A Δ B is the join "
                        + "of the two ordered differences. Equation (42) returns 0 when both inputs "
                        + "are ⊥ and otherwise returns the real quotient f(A Δ B) / f(A ⊔ B). "
                        + "The symbols ⊔ and ⊓ denote the paper’s join and meet.")),
                    Paragraph(Text(
                        "The claim in issue #43787 ranges over bounded, sectionally complemented lattices "
                        + "and real nonnegative, monotone, submodular valuations with f(⊥) = 0 and "
                        + "f(X) > 0 for X ≠ ⊥. A valid assignment selects a complement for every element "
                        + "of every interval from ⊥ and makes each ordered difference independent "
                        + "of the allowed upper bound, as in Eq. (38). If any valid assignment exists, "
                        + "the claim asks for one valid assignment that works for every triangle. "
                        + "Lean supplies a proof that each edge’s join lies below its chosen bound. "
                        + "Bound independence gives the same distance when a common bound is used. "
                        + "Decidable equality implements the bottom test and is available classically. "
                        + "The closed claim ranges over Lean’s Type, which contains the finite witness."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("badica-section-eight-item-three-refutation"),
                DeclarationHandle.Create(Prefix + "result"),
                H("No admissible assignment restores the triangle inequality"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The witness has bottom, top and four pairwise incomparable atoms. "
                        + "The valuation takes values 0 at bottom, 4, 5, 6 and 7 on the atoms, "
                        + "and 8 at top. It is strictly monotone and submodular. "
                        + "Pairing the atoms with values 4 and 5, and those with values 6 and 7, "
                        + "gives a valid assignment.")),
                    Paragraph(Text(
                        "In the top interval each atom has the three other atoms as complements. "
                        + "All remaining interval choices are forced. The 81 tables include all "
                        + "fixed-point-free maps, allowing non-involutive and non-injective choices. "
                        + "Every admissible assignment satisfies upper-bound independence. "
                        + "For each table the kernel checks a strict reverse triangle on distinct "
                        + "atoms by comparing the natural numerators. Each of these edges has join "
                        + "equal to top and denominator 8, so the same strict inequality holds for "
                        + "Eq. (42) in ℝ."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("badica-2026-jaccard-arbitrary-lattices-item-3"),
                    ResolutionKind.Refuted))
        ), []));
}
