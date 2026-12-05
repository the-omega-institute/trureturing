using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.TernaryKernel;

internal sealed class TernaryKernelFibersDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/TernaryKernel/Fibers.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Differences of subset indicators in a common matrix-image fiber characterize ternary kernel bases.",
        H("Ternary kernel bases from equal-image subsets"),
        Blocks(
            Paragraph(Text(
                "Kranthi Priya and Sivakumar ask in arXiv:2611.08244v1, Problem 1.1, which "
                + "finite simple graphs have a basis of the real adjacency null space with entries "
                + "in the alphabet {−1, 0, 1}. The zero kernel admits the empty basis.")),
            Describe.Lean(DescribeId.Create("ternary-span-basis"),
                DeclarationHandle.Create(Prefix + "hasTernaryBasis_iff_span_eq_top"),
                H("The span of all ternary kernel vectors"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Id("TernaryBasis"), F.Open, F.Id("L"), F.Close, F.Sp, F.Iff, F.Sp, F.Open, F.Id("W"), F.Sp, F.Eq, F.Sp, F.Ker, F.Sp, F.Id("L"), F.Sp, F.Land, F.Sp, F.Id("FiniteDimensional"), F.Open, F.Ker, F.Sp, F.Id("L"), F.Close, F.Close))), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let L be a real linear map from C-indexed real functions to R-indexed real "
                    + "functions for arbitrary index types R and C. Let W be the real span of the "
                    + "kernel vectors with coordinates in {−1, 0, 1}. TernaryBasis(L) means the "
                    + "kernel has a finite basis of such vectors, and FiniteDimensional(ker L) "
                    + "means that the kernel has finite dimension over the reals. A finite ternary "
                    + "basis spans the kernel and makes it finite-dimensional. Conversely, if W "
                    + "equals the kernel and the kernel is finite-dimensional, an independent "
                    + "subset of the ternary kernel vectors with the same span is finite and gives a basis."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rectangular-fiber-criterion"),
                DeclarationHandle.Create(Prefix + "hasTernaryBasis_iff_fiberDirections"),
                H("The rectangular fiber criterion"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Id("TernaryBasis"), F.Open, F.Id("A"), F.Close, F.Sp, F.Iff, F.Sp, F.Id("FiberSpan"), F.Open, F.Id("A"), F.Close, F.Sp, F.Eq, F.Sp, F.Ker, F.Sp, F.Id("A")))), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a real matrix with arbitrary rows and finitely many columns, send each column subset "
                    + "to the image of its real indicator. The difference of two indicators in "
                    + "one fiber is ternary and belongs to the kernel. In the other direction, "
                    + "the positive and negative supports of a ternary kernel vector give a "
                    + "pair with equal images, and the difference of their indicators recovers "
                    + "the vector. The kernel has a ternary basis exactly when these differences "
                    + "span it."))), DescribeRole.Theorem),
            new DocumentBlock.Section(H("The neighborhood-count criterion"), Blocks(
                Paragraph(Text(
                    "For a finite simple graph G, let A be its real adjacency matrix. The v-coordinate "
                    + "of A applied to a vertex subset indicator is the number of neighbors of v in that "
                    + "subset. Applying the rectangular fiber criterion to A gives a ternary basis for "
                    + "the real adjacency kernel exactly when the differences of indicators of vertex "
                    + "subsets with equal neighborhood counts at every vertex span that kernel. This "
                    + "gives a finite decision criterion for Problem 1.1. A descriptive structural "
                    + "classification remains open.")))))));
}
