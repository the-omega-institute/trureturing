using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower;

internal sealed class GuptaSharpTwoPowerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/guptaferguson2026additiveenergy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp cyclic labelings at powers of two.",
        H("Sharp cyclic labelings at powers of two"),
        Blocks(
            Describe.Lean(DescribeId.Create("cyclicadjacency"),
                DeclarationHandle.Create(Module + ".cyclicAdjacency"), H("Adjacency in a fixed cyclic labeling"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Pull back a simple graph along the given bijective labeling and take the rational zero-one adjacency matrix."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("poweroftwoclassification"),
                DeclarationHandle.Create(Module + ".PowerOfTwoClassification"), H("Classification at every power of two"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The exponent is r plus one. At order two the matrix is the adjacency of the complete graph. At higher orders, the parity step sets exist and satisfy the scalar tests."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"),
                DeclarationHandle.Create(Module + ".result"), H("Classification of sharp cyclic labelings"),
                StatementSource.FromAuthor(Disp(ResultStatement())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The result fixes the bijection from the cyclic labels to the vertices and assumes an edge. Both Definition 3.12 sharpness and the natural-number equality of Theorem 3.15 are equivalent to the same structural criterion. The order-two case is K₂.")),
                    Paragraph(Text("Pull back G along the labeling. In GuptaSharpSpectralEquality, sharp_iff_spectralEquality identifies the literal Fourier-ratio definition with the directed-edge energy equality, and edgeEnergy_eq_trace_fourth_iff_columnSparse identifies that equality with column sparsity of F A F*. The two factors of the square root of the order multiply to the order in the literal transform. Thus F A F* is the mixed-sign fourierMatrix of the rational labeled adjacency, with the prefactor 1/N. The structural argument uses the parity decomposition and sparseColumns_iff_scalarTests."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("gupta-ferguson-2026-sharp-power-two-labelings"),
                    ResolutionKind.Proved)))));

    private static Formula ResultStatement()
    {
        Formula v = F.Id("V");
        Formula r = F.Id("r");
        Formula g = F.Id("G");
        Formula labeling = F.Id("label");
        Formula order = new Formula.Power(D(2), new Formula.Binary(r, FormulaBinaryOperator.Add, D(1)));
        Formula labeled = Call("comap", g, labeling);
        Formula criterion = Call("PowerOfTwoClassification", r, Call("cyclicAdjacency", g, labeling));
        Formula trace = Call("trace", new Formula.Power(Par(Call("adjMatrix", labeled, F.Id("Nat"))), D(4)));
        Formula spectralEquality = new Formula.Relation(Call("edgeEnergy", labeled), FormulaRelationOperator.Equal,
            new Formula.Binary(new Formula.Power(Par(order), D(2)), FormulaBinaryOperator.Multiply, trace));
        Formula conclusions = Logic(Par(Logic(Call("Sharp", labeled), FormulaLogicOperator.Iff, criterion)),
            FormulaLogicOperator.And, Par(Logic(spectralEquality, FormulaLogicOperator.Iff, criterion)));
        Formula edge = Bind(FormulaQuantifier.Exists, "x", v, Bind(FormulaQuantifier.Exists, "y", v,
            Call("Adj", g, F.Id("x"), F.Id("y"))));
        return All("V", Call("Type", F.Id("u")), All("r", F.Id("Nat"), All("G", Call("SimpleGraph", v),
            All("label", Call("Equiv", Call("ZMod", order), v),
                Logic(Par(edge), FormulaLogicOperator.Implies, conclusions)))));
    }

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula All(string name, Formula type, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, type, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. args]);

    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(left, op, right);

    private static Formula Par(Formula formula) => Seq(Open, formula, Close);
}
