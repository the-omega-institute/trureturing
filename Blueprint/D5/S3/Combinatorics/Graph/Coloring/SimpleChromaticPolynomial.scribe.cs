using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class SimpleChromaticPolynomialDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coloring a finite simple graph is equivalent to coloring its symmetric digraph with acyclic color classes.",
        H("The ordinary chromatic polynomial and clique gluing"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("chromaticpolynomial"),
                DeclarationHandle.Create(Prefix + "chromaticPolynomial"),
                H("Chromatic polynomial from digons"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Replace each undirected edge with both directed arcs and take the dichromatic polynomial of the result."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("eval-chromaticpolynomial-nat"),
                DeclarationHandle.Create(Prefix + "eval_chromaticPolynomial_nat"),
                H("Proper colorings at natural palettes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An edge with equal endpoint colors creates a monochromatic digon. A proper coloring has no monochromatic arc, so each color class is acyclic. The bijection identifies natural evaluations with proper-coloring counts."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("chromaticpolynomial-glue"),
                DeclarationHandle.Create(Prefix + "chromaticPolynomial_glue"),
                H("Product identity for clique gluing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Colorings on both sides paste when they agree on the shared clique. A palette permutation relates any two injective colorings of the clique. Thus the product of the separate coloring counts equals the glued coloring count times the number of palette injections. Equality at natural palettes determines the polynomial identity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cliquenum-glue"),
                DeclarationHandle.Create(Prefix + "cliqueNum_glue"),
                H("Clique number under gluing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A clique meeting a fresh vertex lies in the incoming piece. If it contains only old vertices, all of its adjacencies come from the old graph, since the shared vertices already form a clique. Both sides embed in the union."))),
                DescribeRole.Theorem)), []));
}
