using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Fourier;

internal sealed class GuptaSharpSpectralEqualityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/guptaferguson2026additiveenergy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equality in the spectral edge-energy bound",
        H("Equality in the spectral edge-energy bound"), Blocks(
            Paragraph(Text("Gupta, Ferguson, A. Iosevich, J. Iosevich, Tian and Song, Additive energy and Fourier complexity of graphs, arXiv:2610.31807v1, Definition 3.12 and Theorem 3.15. The vertices of G already carry their fixed labels in ZMod N, with N positive. The edge set for additive energy contains both ordered orientations of every edge. The sum of two ordered edges adds their first and second coordinates separately, all modulo N.")),
            Paragraph(Text("Let A be the zero-one adjacency matrix and F the unitary Fourier matrix. Its entry at (i,x) is the standard additive character at -ix divided by the square root of N. Evaluating stdAddChar_coe on integer representatives gives the paper's negative exponential. The paper's two-dimensional Fourier matrix F A F has entry (i,j) equal to entry (i,-j) of the Hermitian Fourier adjacency B = F A F*. The factor N in the unnormalized edge transform comes from the two factors of the square root of N.")),
            Definition("gupta-directed-edges", "directedEdges", "Directed edges",
                "In Definition 3.1, take the ordered pairs (x,y) such that x and y are adjacent in the fixed cyclic labeling. Both orientations belong to the set."),
            Definition("gupta-edge-energy", "edgeEnergy", "Additive energy of directed edges",
                "Definition 3.3 counts ordered quadruples of directed edges whose first pair and second pair have the same sum in ZMod N × ZMod N."),
            Definition("gupta-fourier-adjacency", "fourierAdjacency", "Fourier adjacency",
                "Section 4 defines the matrix B = F A F*, using the unitary transform with negative character exponent and complex zero-one adjacency."),
            Definition("gupta-sharp-definition", "Sharp", "Sharpness in a fixed labeling",
                "Definition 3.12 requires a positive number of undirected edges. The sum of entry norms of F A F divided by the square root of the sum of squared entry norms equals the sum of absolute adjacency eigenvalues divided by the square root of twice the number of undirected edges."),
            Result("gupta-spectral-sparsity", "edgeEnergy_eq_trace_fourth_iff_columnSparse", "The spectral equality criterion",
                AllLabels(Iff(SpectralEquality(), Call("ColumnSparse", Call("fourierAdjacency", F.Id("G"))))),
                AssessedProvenance.FromLiterature(Source),
                "For graphs with at least one edge, the proof of Theorem 3.15 around (3.8) identifies equality in the spectral bound with the nonzero entries of F A F occupying distinct rows and columns. Section 4 transfers the criterion to the Hermitian B = F A F* by the column permutation that negates the frequency index. Hermiticity makes column sparsity equivalent to sparsity of both rows and columns. In the Lean formulation, the edgeless case also satisfies the equivalence because the directed-edge energy, adjacency matrix and Fourier adjacency all vanish. Grouping edge pairs by their sum gives a counting function whose squared sum is additive energy. Its unnormalized Fourier transform is the square of the raw edge transform. Parseval and column negation give N squared times the sum of fourth powers of the entry norms of B. Unitary similarity preserves the trace of the fourth power. The excess over the entrywise fourth moment is a sum of nonnegative row cross-products and squared off-diagonal entries of B B*. A zero excess forces each row to have at most one nonzero entry. Conversely, column sparsity and Hermiticity make both sums vanish."),
            Result("gupta-sharpness-equivalence", "sharp_iff_spectralEquality", "The fixed-label sharpness equivalence",
                AllLabels(Imp(PositiveEdgeCount(), Iff(Call("Sharp", F.Id("G")), SpectralEquality()))),
                AssessedProvenance.FromLiterature(Source),
                "Theorem 3.15 states that equality in the spectral bound is equivalent to sharpness for a fixed labeling of a graph with at least one edge. Definition 3.12 equates the entrywise Fourier ratio with the sum of absolute adjacency eigenvalues divided by the square root of twice the number of edges. The squared entrywise 2-norm of F A F equals twice that edge count. The common positive denominator cancels. The spectral sign of B gives a unitary matrix whose trace pairing with B is its absolute eigenvalue sum. Equality in the entrywise bound forces every occupied position to match a unit-modulus entry of that unitary matrix, which permits at most one per column. Conversely, for sparse B the positive semidefinite square root of B* B is diagonal with diagonal entries the row sums of the moduli. Its trace is the absolute eigenvalue sum. The trace of A to the fourth can be taken over the natural numbers because the entries of A are zero or one."))));

    private static DocumentBlock Definition(string id, string name, string title, string description) =>
        Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(description))), DescribeRole.Definition);

    private static DocumentBlock Result(string id, string name, string title, Formula statement,
        AssessedProvenance provenance, string proof) =>
        Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance,
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. args]);

    private static Formula AllLabels(Formula body)
    {
        Formula n = F.Id("N");
        return All("N", F.Id("Nat"), Seq(OpenBracket, Call("NeZero", n), CloseBracket, Sp,
            All("G", Call("SimpleGraph", Call("ZMod", n)), Seq(OpenBracket,
                Call("DecidableRel", Seq(F.Id("G"), Dot, F.Id("Adj"))), CloseBracket, Sp, body))));
    }

    private static Formula PositiveEdgeCount() =>
        new Formula.Relation(D(0), FormulaRelationOperator.LessThan,
            Seq(F.Id("G"), Dot, F.Id("edgeFinset"), Dot, F.Id("card")));

    private static Formula SpectralEquality()
    {
        Formula g = F.Id("G");
        Formula nSquared = new Formula.Power(F.Id("N"), D(2));
        Formula adjacency = Seq(Open, Call("adjMatrix", g, F.Id("Nat")), Close);
        Formula traceFourth = Call("trace", new Formula.Power(adjacency, D(4)));
        return new Formula.Relation(Call("edgeEnergy", g), FormulaRelationOperator.Equal,
            new Formula.Binary(nSquared, FormulaBinaryOperator.Multiply, traceFourth));
    }

    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
