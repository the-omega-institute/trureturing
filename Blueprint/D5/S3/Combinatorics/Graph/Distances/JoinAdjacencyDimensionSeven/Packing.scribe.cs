using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionSeven;

internal sealed class SevenAdjacencyPackingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Packing.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A recursive packing of five-point blocks covers pairs without repetition.",
        H("Five-point packings"),
        Blocks(
            Node("packing", "Recursive block family", StatementSource.WithoutFormula(),
                "At each nonterminal node split the points into five groups of the largest common size m coprime to six that fits. Each pair a,b of residues modulo m contributes the transversal with coordinates a, b, a+b, a+2b, a+3b. Then recurse in each of the five groups. A depth-zero packing is empty.",
                DescribeRole.Definition),
            Node("card_of_mem_packing", "Block size", StatementSource.WithoutFormula(),
                "Each member of the packing at every natural order and depth has exactly five points. At a split each transversal has a point in each group, and each recursive embedding preserves cardinality."),
            Node("eq_of_pair_mem_packing", "Uniqueness for pairs", StatementSource.WithoutFormula(),
                "Two distinct points shared by two blocks force equality of the blocks. Points in one group reduce to the corresponding child. For two different coordinate positions, the determinant of the coordinate map is a unit modulo m, so the two points determine the transversal."),
            Node("packing_lower_bound", "Number of blocks at each depth",
                StatementSource.FromAuthor(Disp(All(Seq(
                    Power(F.Id("n"), D(2)), Sp, Leq, Sp,
                    D(2, 0), Sp, F.Id("B"), Open, F.Id("n"), Comma, F.Id("d"), Close,
                    Sp, Plus, Sp, D(3, 8), Sp, F.Id("d"), Sp, F.Id("n"), Sp, Plus, Sp, F.Id("n"), Sp,
                    new Formula.Floor(new Formula.Fraction(F.Id("n"), Power(D(5), F.Id("d")))))))),
                "Here B(n,d) is the cardinality of the packing. A split leaves at most 19 points unused and contributes m² transversals. Induction bounds the total rounding loss by 38dn in the displayed squared-order estimate and accounts separately for the terminal groups."))));

    private static Formula All(Formula body)
    {
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), naturals,
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("d"), naturals, body));
    }

    private static Formula Power(Formula a, Formula b) => Seq(a, Caret, Grp(b));

    private static DocumentBlock Node(string name, string title, StatementSource statement,
        string explanation, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create("seven-adjacency-packing-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Owner + name), H(title), statement, AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);
}
