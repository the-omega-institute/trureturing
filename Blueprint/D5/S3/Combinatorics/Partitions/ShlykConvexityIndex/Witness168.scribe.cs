using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.ShlykConvexityIndex;

internal sealed class Witness168Document : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/Partitions/ShlykConvexityIndex/Witness168";
    private const string Theorem = Gid + ".partition168_has_convexity_index_six";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The partition 3 + 5 + 24 + 41 + 42 + 53 of 168 has convexity index six.",
        H("An exact convexity-index-six witness at 168"),
        Blocks(
            Paragraph(Text("Write x for the Lean multiplicity vector partition168. It has one copy of each part 3, 5, 24, 41, 42 and 53, and zero elsewhere. Coordinate s in Fin 168 denotes part size s.val + 1. Write P(x) for the weighted total of x and R(x, r) for the existence of r pairwise distinct partitions of 168, each different from x, whose coordinatewise weighted average is x. The weights are strictly positive real numbers and sum to one.")),
            Describe.Lean(DescribeId.Create("partition168-has-convexity-index-six"), DeclarationHandle.Create(Theorem),
                H("The specified partition requires exactly six summands"),
                StatementSource.FromAuthor(Disp(ExactIndex())),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/shlyk2026partitionconvexity")),
                Blocks(
                    Paragraph(Text("At every coordinate where x is zero, every summand has zero multiplicity. Indeed, the weighted coordinate sum is zero and all multiplicities are nonnegative with strictly positive weights. Restriction to the six part sizes and extension by zero are inverse on these supported vectors. They preserve distinctness, exclusion of x, and the coordinatewise average with its original weights. The restricted center is X = (1, 1, 1, 1, 1, 1) and the supported partitions are the natural tuples (a, b, c, d, e, f) satisfying the following equation.")),
                    Display(Equal(FiberTotal(), Num(168))),
                    Paragraph(Text("The finite check enumerates f, e, d and c in that order. Each count is bounded by the remaining total divided by its part size, rounded down. At residual mass R, the equation 3a + 5b = R forces b congruent to 2R modulo 3 and 5b at most R. Every such b gives a unique a. These bounds cover all 235 points in the supported fiber, including X.")),
                    Paragraph(Text("In the fixed part order, the first five alternatives A through E and the sixth alternative F have these multiplicities.")),
                    Display(new Formula.Aligned([
                        Equal(F.Id("A"), Tuple(1, 0, 0, 3, 1, 0)),
                        Equal(F.Id("B"), Tuple(0, 0, 7, 0, 0, 0)),
                        Equal(F.Id("C"), Tuple(0, 4, 0, 0, 1, 2)),
                        Equal(F.Id("D"), Tuple(0, 0, 0, 0, 4, 0)),
                        Equal(F.Id("E"), Tuple(3, 0, 0, 0, 0, 3)),
                        Equal(F.Id("F"), Tuple(0, 4, 1, 2, 1, 0))
                    ])),
                    Paragraph(Text("All six are distinct other partitions. Their weighted sum with integer coefficients satisfies the following identity. Dividing by eight gives positive weights summing to one, and extension by zero gives the six-term representation on the full partition carrier.")),
                    Display(Equal(Add(Add(Add(Add(Add(Multiply(Num(2), F.Id("A")), F.Id("B")),
                        F.Id("C")), F.Id("D")), Multiply(Num(2), F.Id("E"))), F.Id("F")), Multiply(Num(8), F.Id("X")))),
                    Paragraph(Text("The finite check uses the following five coefficient vectors, in order for A through E. For each vector, only X and the corresponding alternative reach or exceed the form's value at X. Omitting that alternative leaves every allowed summand strictly below the value at X. Applying the form to the weighted average gives the same strict inequality for X, so each of A through E must occur.")),
                    Display(new Formula.Aligned([
                        Tuple(0, 7, 48, 88, 84, 112),
                        Tuple(0, 5, 36, 60, 60, 80),
                        Tuple(0, 11, 60, 105, 105, 140),
                        Tuple(0, 3, 27, 46, 51, 63),
                        Tuple(0, 2, 24, 42, 42, 59)
                    ])),
                    Paragraph(Text("All five forced alternatives satisfy 6a + 3b = 2d + 6f. At X the two sides are 9 and 8. The equality is preserved under real weighted sums, so any representation of X must include a further alternative. The argument gives the lower bound for arbitrary positive real weights."))),
                DescribeRole.Theorem),
            Paragraph(
                Text("Let "), Math(FirstTotal()),
                Text(" be the first positive total admitting any partition of convexity index six in Shlyk's sense. The Lean witness gives "),
                Math(Le(FirstTotal(), Num(168))),
                Text(".")),
            Paragraph(
                Text("An independent computer-assisted proof uses a support-dimension bound and exhaustive replay of exact certificates to exclude convexity index six for every positive total from 1 through 167. Together with the witness, this establishes "),
                Math(Equal(FirstTotal(), Num(168))),
                Text(". [Issue #36748, first-total result](https://github.com/the-omega-institute/trureturing/issues/36748#issuecomment-7295320499)")))));

    private static Formula ExactIndex()
    {
        var x = F.Id("x");
        var r = F.Id("r");
        var minimum = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("r"),
            Seq(Mathbb, Grp(F.Id("N"))), Par(new Formula.Logic(Call("R", x, r),
                FormulaLogicOperator.Implies, Le(Num(6), r))));
        return new Formula.Logic(Equal(Call("P", x), Num(168)), FormulaLogicOperator.And,
            new Formula.Logic(Call("R", x, Num(6)), FormulaLogicOperator.And, minimum));
    }

    private static Formula FiberTotal() => Add(Add(Add(Add(Add(
        Multiply(Num(3), F.Id("a")), Multiply(Num(5), F.Id("b"))), Multiply(Num(24), F.Id("c"))),
        Multiply(Num(41), F.Id("d"))), Multiply(Num(42), F.Id("e"))), Multiply(Num(53), F.Id("f")));

    private static Formula FirstTotal() => new Formula.Subscript(F.Id("n"), Num(6));

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Par(Formula formula) => Seq(Open, formula, Close);

    private static DocumentBlock Display(Formula formula) => new DocumentBlock.DisplayFormula(Disp(formula));

    private static Formula Tuple(params long[] coordinates)
    {
        var entries = new List<Formula> { Open, Num(coordinates[0]) };
        foreach (var coordinate in coordinates.Skip(1))
            entries.AddRange([Comma, Sp, Num(coordinate)]);
        entries.Add(Close);
        return Seq([.. entries]);
    }
}
