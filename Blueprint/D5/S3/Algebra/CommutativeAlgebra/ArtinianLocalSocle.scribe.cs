using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class ArtinianLocalSocleDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CommutativeAlgebra/ArtinianLocalSocle.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The simple-socle criterion for self-injectivity in a commutative Artinian local ring.",
        H("The socle and self-injectivity"),
        Blocks(Describe.Lean(DescribeId.Create("criterion"),
            DeclarationHandle.Create(Owner + "injective_iff_socle_generated"),
            H("The Artinian local criterion"), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text(
                    "Let R be a commutative Artinian local ring with maximal ideal m. The module " +
                    "R over itself is injective if and only if the following holds. For every " +
                    "nonzero h in R annihilated by m and every z in R annihilated by m, there " +
                    "exists b in R with bh = z.")),
                Paragraph(Text(
                    "Suppose the stated condition holds. For a simple module, evaluation at " +
                    "a nonzero generator embeds its dual into the submodule annihilated by m. " +
                    "The image is either zero or simple, so the dual has length at most one. " +
                    "For a finite-length module M, use induction along a composition series. " +
                    "If N is a submodule with simple quotient, the kernel of restriction from " +
                    "the dual of M to the dual of N is the dual of M/N. Length additivity " +
                    "bounds the length of the dual of M by the length of M.")),
                Paragraph(Text(
                    "For an ideal I, restriction from the dual of R to the dual of I has kernel " +
                    "the dual of R/I. Since the dual of R is equivalent to R, length additivity " +
                    "and the bound for the dual of R/I show that the restriction image has " +
                    "length at least the length of I. The bound for the dual of I forces the " +
                    "image to be the entire dual. Baer's criterion gives injectivity.")),
                Paragraph(Text(
                    "Conversely, if R is injective over itself, extend the linear map from " +
                    "the principal ideal Rh to R that sends h to z. An element killing nonzero h " +
                    "belongs to m, so it also kills z and the map is well-defined. The extension " +
                    "is multiplication by its value at 1. That value supplies b."))),
            DescribeRole.Theorem))));
}
