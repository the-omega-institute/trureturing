using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class FivePrimePhaseRelationsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fill the private pivots with negative sums of the independent residues in their rows and columns. For each natural b, L denotes the integral row and column lattice, B the row labels, W the total absolute exponent, U the augmentation, and R the row incidence vector.",
        H("Finite characters of the intersection phase space"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("average-filled-character"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseRelations.average_filled_character"),
                H("Character mean on the product-one space"),
                StatementSource.FromAuthor(Disp(AverageCharacter(true))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(StrataLint.Scribe.DefinitionDsl.Text("The slots consist of b row pivots, two column pivots, and two free positions at each intersection. Each free coefficient after filling the pivots is v(cell) − v(row pivot) − v(column pivot). Its absolute value is at most the total weight of v. At weight at most ten it vanishes modulo eleven exactly when it vanishes as an integer.")),
                    Paragraph(StrataLint.Scribe.DefinitionDsl.Text("The additive character of the pairing with the free residues has mean one when all the reduced coefficients vanish. Otherwise a draw supported on one nonzero coefficient detects a nontrivial character, whose uniform sum is zero. Vanishing of the reduced coefficients reconstructs the row and column lattice from the private pivots."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("short-relations"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseRelations.short_relations"),
                H("Low-weight row and column relations"),
                StatementSource.FromAuthor(Disp(ShortRelations())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(StrataLint.Scribe.DefinitionDsl.Text("Write c and d for the column coefficients and r for the row coefficients. The weight is |c| + |d| plus the sum of |r| + 2|r+c| + 2|r+d| over the rows. The augmentation is five times the sum of the row coefficients plus (2b+1)(c+d).")),
                    Paragraph(StrataLint.Scribe.DefinitionDsl.Text("Unequal column coefficients force weight at least 2b+1. Equal coefficients t give the lower bound (b+2)|t| plus three times the sum of |r+t|. When t is nonzero and the weight is at most ten, |t| is one and every row coefficient equals −t. The augmentation is then (2−b)t, with magnitude at least four.")),
                    Paragraph(StrataLint.Scribe.DefinitionDsl.Text("When the columns vanish, the weight and augmentation are multiples of five. A nonzero balanced relation of weight at most ten has one row coefficient 1 and a different row coefficient −1. A nonzero relation has weight at least five."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("average-independent-character"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseRelations.average_independent_character"),
                H("Character mean on the full finite torus"),
                StatementSource.FromAuthor(Disp(AverageCharacter(false))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(StrataLint.Scribe.DefinitionDsl.Text("Before filling any pivots, a weight-at-most-ten character has mean one for the zero exponent and zero for every other exponent. Each coordinate coefficient has magnitude at most ten, so a nonzero coefficient survives reduction modulo eleven."))),
                DescribeRole.Theorem))));

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(V(name), [.. args]);
    private static Formula And(Formula left, Formula right) => Seq(left, Sp, Land, Sp, right);
    private static Formula Parens(Formula value) => Seq(Open, value, Close);

    private static Formula AverageCharacter(bool filled)
    {
        Formula v = V("v"), x = V("x");
        Formula exponent = filled ? Call("fill", x) : x;
        Formula condition = filled ? Seq(v, Sp, InMacro, Sp, V("L")) : Seq(v, Sp, Eq, Sp, D(0));
        Formula expectation = Call("E", new Formula.Subscript(V("chi"), v), exponent);
        Formula indicator = new Formula.Subscript(D(1), condition);
        return Seq(Call("W", v), Sp, Leq, Sp, D(1, 0), Sp, Rightarrow, Sp,
            expectation, Sp, Eq, Sp, indicator);
    }

    private static Formula ShortRelations()
    {
        Formula v = V("v"), a = V("a"), s = V("s");
        Formula u = Call("U", v), w = Call("W", v);
        Formula rowDifference = Seq(v, Sp, Eq, Sp, Call("R", a), Sp, Minus, Sp, Call("R", s));
        Formula nonzero = Seq(Exists, Sp, a, Comma, s, Sp, InMacro, Sp, V("B"), Comma, Sp,
            And(Seq(a, Sp, Neq, Sp, s), rowDifference));
        Formula zero = Seq(v, Sp, Eq, Sp, D(0));
        Formula balanced = Parens(Seq(u, Sp, Eq, Sp, D(0), Sp, Rightarrow, Sp,
            Parens(Seq(zero, Sp, Lor, Sp, Parens(nonzero)))));
        Formula small = Parens(Seq(w, Sp, Leq, Sp, D(4), Sp, Rightarrow, Sp, zero));
        Formula conclusions = And(balanced, And(Seq(u, Sp, Neq, Sp, D(2)), small));
        return Seq(And(Seq(D(6), Sp, Leq, Sp, V("b")),
            And(Seq(v, Sp, InMacro, Sp, V("L")), Seq(w, Sp, Leq, Sp, D(1, 0)))),
            Sp, Rightarrow, Sp, Parens(conclusions));
    }
}
