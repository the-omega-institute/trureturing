using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid;

internal sealed class PhylogeneticRecursiveMinorsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/RecursiveMinors";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/grinbergliber2026phylogenetic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Least-exponent coefficients of arbitrary recursive tree minors.", "evidence-not-specified-by-formal-manifest"),
        H("Least-exponent coefficients of arbitrary recursive tree minors"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("phylogenetic-recursiveminors-renamed-product-witness"),
                DeclarationHandle.Create(Module + ".renamed_product_witness"), H("Disjoint child variables"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("When factors use separate child variable types, the product of chosen monomials of coefficient one has coefficient one after injection into their disjoint sum. The product is multiaffine when all child factors are multiaffine."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-recursiveminors-unbalanced-block-minor"),
                DeclarationHandle.Create(Module + ".unbalanced_block_minor"), H("Unbalanced selections vanish"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A row and column selection spanning unequal counts in some child has zero determinant in the child block matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-recursiveminors-childblockminor-balanced"),
                DeclarationHandle.Create(Module + ".childBlockMinor_balanced"), H("Balanced child leading coefficient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For balanced row and column embeddings the child minor has its lower bound at the sum of child exponents and selected row costs. At that bound there is a coefficient one monomial and the coefficient polynomial is multiaffine."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-recursiveminors-childblockminor-minimum"),
                DeclarationHandle.Create(Module + ".childBlockMinor_minimum"), H("Least exponent across intermediate choices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("All intermediate row choices vanish below the column exponent and have multiaffine coefficients there. Taking the initial rows in every child block attains that bound with a monomial of coefficient one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-recursiveminors-node-minorleadingcoefficients"),
                DeclarationHandle.Create(Module + ".node_minorLeadingCoefficients"), H("The node induction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assuming concavity on the child edges and the strengthened minor property for each child gives the strengthened minor property of the parent matrix via generic mixing."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-recursiveminors-recursiveminortheorem"),
                DeclarationHandle.Create(Module + ".recursiveMinorTheorem"), H("Every recursive minor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every finite tree satisfying recursive edge concavity, every square minor satisfies the strengthened leading-coefficient property. Leaf matrices are identities of size zero or one, and the node result supplies induction."))),
                DescribeRole.Theorem))));
}
