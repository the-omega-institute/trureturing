using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class FullDimensionSpecialFiberIncidenceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CommutativeAlgebra/FullDimensionSpecialFiberIncidence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A full-dimensional component meets a minimal component of a principal special fiber.",
        H("Incidence of full-dimensional components with a regular parameter fiber"),
        Blocks(Describe.Lean(DescribeId.Create("exists-minimal-prime-span-singleton-le-of-full-dimension"),
            DeclarationHandle.Create(Owner + "exists_minimalPrime_span_singleton_le_of_full_dimension"),
            H("Existence of an incident minimal prime over a parameter"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text(
                    "Let k be a field and A a commutative k-algebra of finite type. Let t be a " +
                    "non-zero-divisor in A, and let P be a minimal prime ideal of A such that " +
                    "the Krull dimension of A/P equals the Krull dimension of A. If the image " +
                    "of t in A/P is a nonunit, there exists an ideal Q minimal prime over " +
                    "the principal ideal (t) of A with P contained in Q.")),
                Paragraph(Text(
                    "Noether normalization expresses the affine domain A/P as an integral " +
                    "extension of a polynomial ring over k. Every maximal ideal of the " +
                    "polynomial ring has full height, by induction on the number of variables, " +
                    "using contraction of maximal ideals over Jacobson rings and the polynomial " +
                    "height formula. Going down lifts a chain of that length to any maximal " +
                    "ideal of A/P, and incomparability bounds the lengths of chains in A/P " +
                    "by the dimension of the polynomial ring. Thus each maximal ideal of " +
                    "A/P has full height.")),
                Paragraph(Text(
                    "Choose a maximal ideal containing the image of t in A/P and a prime chain " +
                    "of full length ending there. The principal ideal height theorem, through " +
                    "the prime-chain replacement lemma, supplies a chain of equal length whose " +
                    "second prime contains the image of t. Inverse image under the quotient map " +
                    "gives a strict chain of full length in A, with P contained in each prime. " +
                    "The prime at index one has height at most one. Every minimal prime of A " +
                    "avoids the non-zero-divisor t, so every prime containing (t) has height " +
                    "at least one. The prime at index one is therefore minimal over (t)."))),
            DescribeRole.Theorem),
            new DocumentBlock.Section(H("Use in Question 2.18"),
                Blocks(Paragraph(Text(
                    "This incidence theorem supplies a minimal component of the special fiber " +
                    "meeting a prescribed full-dimensional minimal component of the Rees algebra " +
                    "in Question 2.18 of Cummings and Da Silva. The application still requires " +
                    "the component dimension equality and the nonunit condition for the image " +
                    "of the regular parameter in the actual Rees presentation. " +
                    "<https://arxiv.org/html/2612.22507v1#S2.E18>")))))));
}
