using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Dynamics;

internal sealed class RationalCompressionDilationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ObserverMemory/Dynamics/RationalCompressionDilation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Gram-factor projection completion, exact real rank, and a sharp rational family.",
        H("Projection Completion and Auxiliary Dimension"),
        Blocks(
            Paragraph(Text("I and J are finite index types, with decidable equality on I. "
                + "K is a linearly ordered field. Real matrix inequalities use positive semidefinite order. Mat gives the row index, column index and field. "
                + "For a matrix R on the sum of two index types, upperLeft extracts its first diagonal block.")),
            Node("compression_gram_iff", "The Gram-factor criterion", CompletionFormula(),
                "The first diagonal block of the projection equation gives the necessary Gram identity. "
                + "For the converse invert A on its range, giving C, and use B transpose C B in the last diagonal block. The null Gram of "
                + "(1 minus A C) B forces that matrix to vanish.", DescribeRole.Theorem),
            Node("real_projection_dimension", "Exact real auxiliary dimension", RealFormula(),
                "For a positive contraction, the defect is positive semidefinite. Its nonzero "
                + "eigenvalues give a real Gram factor with exactly the rank of the defect as its "
                + "column count. The rank of any Gram factor is at most its number of columns.",
                DescribeRole.Theorem),
            Node("sharpCompression", "The sharp diagonal compression", DiagonalFormula(),
                "Use m diagonal entries equal to one half and a final entry equal to one eighth.",
                DescribeRole.Definition),
            Node("sharp_projection_dimension", "Exact rational auxiliary dimension", SharpFormula(),
                "Align the first unit row by a rational reflection and remove its coordinate. The final "
                + "row has squared norm seven after scaling and requires four coordinates by "
                + "Gauss–Legendre. The four coordinates (2,1,1,1) attain this bound.",
                DescribeRole.Theorem))));

    private static DocumentBlock.Describe Node(string name, string title, Formula formula,
        string note, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("rational-compression-" + name.Split('.')[^1]
            .ToLowerInvariant().Replace('_', '-')), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(note))), role);

    private static Formula App(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula EqTo(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula And(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.And, y);
    private static Formula Iff(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Iff, y);
    private static Formula Implies(Formula x, Formula y) =>
        new Formula.Logic(x, FormulaLogicOperator.Implies, y);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Mul(Formula x, Formula y) => Seq(x, Sp, Cdot, Sp, y);
    private static Formula T(Formula x) => new Formula.Power(x, F.Id("T"));
    private static Formula All(Formula v, Formula type, Formula body) =>
        Seq(Forall, Sp, Par(Seq(v, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Ex(Formula v, Formula type, Formula body) =>
        Seq(Exists, Sp, Par(Seq(v, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Rat => Seq(Mathbb, Grp(F.Id("Q")));
    private static Formula Idx(Formula size) => App("Fin", size);
    private static Formula PlusOne(Formula n) => Seq(n, Sp, Plus, Sp, D(1));
    private static Formula Mat(Formula rows, Formula cols, Formula field) =>
        App("Mat", rows, cols, field);
    private static Formula Projection(Formula a, Formula i, Formula j, Formula field)
    {
        Formula r = F.Id("R"), sum = App("Sum", i, j);
        return Ex(r, Mat(sum, sum, field), Par(And(EqTo(T(r), r),
            And(EqTo(Mul(r, r), r), EqTo(App("upperLeft", r), a)))));
    }

    private static Formula CompletionFormula()
    {
        Formula i = F.Id("I"), j = F.Id("J"), k = F.Id("K");
        Formula a = F.Id("A"), b = F.Id("B");
        Formula gram = Ex(b, Mat(i, j, k), EqTo(Mul(b, T(b)), Defect(a)));
        return All(a, Mat(i, i, k), Implies(EqTo(T(a), a),
            Par(Iff(Par(Projection(a, i, j, k)), Par(gram)))));
    }

    private static Formula Defect(Formula a) => Mul(a, Par(Seq(D(1), Sp, Minus, Sp, a)));

    private static Formula Le(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.LessThanOrEqual, y);

    private static Formula RealFormula()
    {
        Formula i = F.Id("I"), a = F.Id("A"), n = F.Id("n");
        Formula r = Seq(Mathbb, Grp(F.Id("R")));
        Formula bounds = And(Le(D(0), a), Le(a, D(1)));
        return All(a, Mat(i, i, r), All(n, Nat, Implies(Par(bounds),
            Par(Iff(Par(Projection(a, i, Idx(n), r)), Le(App("rank", Defect(a)), n))))));
    }

    private static Formula DiagonalFormula()
    {
        Formula m = F.Id("m"), i = F.Id("i");
        Formula values = App("if", EqTo(i, App("last", m)),
            new Formula.Fraction(D(1), D(8)), new Formula.Fraction(D(1), D(2)));
        return All(m, Nat, EqTo(App("sharpCompression", m),
            App("diagonal", Seq(Lambda, Sp, i, Sp, InMacro, Sp, Idx(PlusOne(m)),
                Sp, Mapsto, Sp, values))));
    }

    private static Formula SharpFormula()
    {
        Formula m = F.Id("m"), n = F.Id("n");
        Formula size = new Formula.Relation(Seq(m, Sp, Plus, Sp, D(4)),
            FormulaRelationOperator.LessThanOrEqual, n);
        return All(m, Nat, All(n, Nat,
            Iff(Par(Projection(App("sharpCompression", m), Idx(PlusOne(m)), Idx(n), Rat)), size)));
    }
}
