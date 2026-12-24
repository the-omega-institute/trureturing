using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.FiniteRings.Telveenus;

internal sealed class CountsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/FiniteRings/Telveenus/Counts";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/telveenus2026permutationpolynomials");
    private static readonly DeclarationHandle PermutationCard =
        DeclarationHandle.Create(Module + ".cubic_permutation_card");
    private static readonly DeclarationHandle CompleteCard =
        DeclarationHandle.Create(Module + ".cubic_complete_card");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The residue field sizes and the reduction kernel size give both exact cubic counts for every n > 2.",
        H("Exact cubic counts over Telveenus's T-quaternion ring"),
        Blocks(
            Paragraph(Text(
                "Section 4 of Telveenus's paper (arXiv:2608.09136v2, p. 8) asks for a formula or a relation between "
                + "cubic permutation and complete permutation polynomials over the T-quaternion "
                + "ring for n > 2. Write its elements as w + at with t = i + j + k. "
                + "The quaternion cross terms cancel in pairs, so t² = −3. The resulting "
                + "ring is (ℤ/nℤ)[t]/(t² + 3).")),
            Paragraph(Text(
                "Take the multiset of residue field sizes q of this ring. Each distinct "
                + "prime p dividing n contributes one p for p = 2 or 3, two copies of p for "
                + "p ≡ 1 mod 3, and one p² for p ≡ 2 mod 3 with p > 3. Let K be n² divided "
                + "by the product of these sizes. This is the size of the kernel of reduction "
                + "to the product of the residue fields.")),
            Describe.Lean(
                DescribeId.Create("cubic-permutation-card"),
                PermutationCard,
                H("Exact cubic permutation polynomial count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For n > 2, count the formal polynomials of degree three whose evaluation is "
                    + "bijective. All constants are included. The count is K³(ηK − 1) times the "
                    + "product of q(q − 1) over the residue fields, where η = 2 if 3 divides n "
                    + "and η = 1 otherwise. The prime 3 contributes the extra factor in the "
                    + "unrestricted product. Subtract the product of prime-power counts with "
                    + "cubic coefficient zero to obtain the exact-degree count."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("telveenus-2026-cubic-permutation-count"),
                    ResolutionKind.Proved,
                    additionalMembers: [CompleteCard])),
            Describe.Lean(
                DescribeId.Create("cubic-complete-card"),
                CompleteCard,
                H("Exact cubic complete permutation polynomial count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For n > 2, count the formal polynomials of degree three for which both f and "
                    + "f + X evaluate bijectively. All constants are included. The count is "
                    + "K³(K − 1) times the product of q(q − 2) over the residue fields. "
                    + "There is no extra factor at 3 for completeness. The factor at q = 2 "
                    + "gives zero for every even modulus."))),
                DescribeRole.Theorem))));
}
