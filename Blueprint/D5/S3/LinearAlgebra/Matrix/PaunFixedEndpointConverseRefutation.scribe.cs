using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class PaunFixedEndpointConverseRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/Matrix/PaunFixedEndpointConverseRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/paun2026gplusmethod");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two real row-stochastic factors refute the converse with fixed endpoint partitions.",
        H("Păun’s Fixed-Endpoint Partition Converse"),
        Blocks(
            Definition("paun-row-allowable", "Nonnegative row-allowable matrices", "RowAllowable",
                AllowableFormula(), "Each row has a positive entry and every matrix entry is nonnegative."),
            Definition("paun-bracketed-positive", "Bracketed positivity", "BracketedPositive",
                BracketedFormula(), "Partition(n) is the type of Finpartitions of the entire Fin(n). "
                    + "Each block is nonempty. Parts lists all disjoint blocks, which cover the index set."),
            Definition("paun-partition-chain", "A chain with prescribed endpoints", "HasPartitionChain",
                ChainFormula(), "The dimensions are d(0) through d(t). Factors(t,d) assigns each "
                    + "i in Fin(t) a real matrix with d(i) rows and d(i+1) columns. "
                    + "The family Δ assigns a whole partition to each of the t+1 positions."),
            Definition("paun-fixed-endpoint-claim", "Necessity for Theorem 1.21", "claim",
                ClaimFormula(), "The left endpoint has a single block containing every row. "
                    + "The right endpoint partitions the columns into singletons. "
                    + "The product multiplies the factors in their given order."),
            Describe.Lean(DescribeId.Create("paun-fixed-endpoint-refuted"),
                DeclarationHandle.Create(Prefix + "result"), H("The fixed-endpoint converse is false"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The two factors have rows (1, 0), (1, 0) and "
                    + "(1/2, 1/2), (1, 0), respectively. Each factor is row-stochastic "
                    + "and each entry of the product is 1/2. To satisfy the first factor, "
                    + "every intermediate block must contain the first index. Disjointness "
                    + "then gives a single block, and coverage puts the second row in it. "
                    + "For the output singleton containing the second column, that row has "
                    + "sum zero in the second factor."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("paun-2026-row-allowable-partition-converses"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Definition(string id, string title, string name, Formula formula,
        string prose) => Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
        H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromLiterature(Source),
        Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula AllowableFormula()
    {
        var m = F.Id("m");
        var n = F.Id("n");
        var a = F.Id("A");
        var i = F.Id("i");
        var j = F.Id("j");
        var entry = Call("entry", a, i, j);
        return All("m", Nat(), All("n", Nat(), All("A", Mat(m, n),
            Iff(Call("RowAllowable", a),
                And(All("i", Fin(m), All("j", Fin(n), Le(Num(0), entry))),
                    All("i", Fin(m), ExistsVar("j", Fin(n), Less(Num(0), entry))))))));
    }

    private static Formula BracketedFormula()
    {
        var m = F.Id("m");
        var n = F.Id("n");
        var a = F.Id("A");
        var u = F.Id("U");
        var v = F.Id("V");
        var r = F.Id("R");
        var c = F.Id("C");
        var i = F.Id("i");
        var j = F.Id("j");
        var rowSum = Seq(Sum, Underscore, Grp(Member(j, v)), Sp, Call("entry", a, i, j));
        var positiveRows = All("i", Fin(m), Implies(Member(i, u), Less(Num(0), rowSum)));
        var chosenBlock = ExistsVar("U", Call("Finset", Fin(m)),
            And(Member(u, Call("parts", r)), positiveRows));
        return All("m", Nat(), All("n", Nat(), All("A", Mat(m, n),
            All("R", Call("Partition", m), All("C", Call("Partition", n),
                Iff(Call("BracketedPositive", a, r, c),
                    All("V", Call("Finset", Fin(n)),
                        Implies(Member(v, Call("parts", c)), chosenBlock))))))));
    }

    private static Formula ChainFormula()
    {
        var t = F.Id("t");
        var d = F.Id("d");
        var m = F.Id("M");
        var r = F.Id("R");
        var c = F.Id("C");
        var i = F.Id("i");
        var delta = F.Id("D");
        var factorsPositive = All("i", Fin(t),
            Call("BracketedPositive", At(m, i), At(delta, i), At(delta, Add(i, Num(1)))));
        var partitions = ExistsVar("D", Call("PartitionFamily", t, d),
            And(Equal(At(delta, Num(0)), r), And(Equal(At(delta, t), c), factorsPositive)));
        return All("t", Nat(), All("d", Dimensions(t), All("M", Call("Factors", t, d),
            All("R", Call("Partition", At(d, Num(0))), All("C", Call("Partition", At(d, t)),
                Iff(Call("HasPartitionChain", m, r, c), partitions))))));
    }

    private static Formula ClaimFormula()
    {
        var t = F.Id("t");
        var d = F.Id("d");
        var m = F.Id("M");
        var i = F.Id("i");
        var j = F.Id("j");
        var rows = At(d, Num(0));
        var cols = At(d, t);
        var positiveDimensions = All("i", Fin(Add(t, Num(1))), Less(Num(0), At(d, i)));
        var allowable = All("i", Fin(t), Call("RowAllowable", At(m, i)));
        var positiveProduct = All("i", Fin(rows), All("j", Fin(cols),
            Less(Num(0), Call("entry", Call("product", d, m), i, j))));
        var chain = Call("HasPartitionChain", m, Call("oneBlock", rows), Call("singletons", cols));
        return Iff(F.Id("claim"), All("t", Nat(), Implies(Le(Num(2), t),
            All("d", Dimensions(t), Implies(positiveDimensions,
                All("M", Call("Factors", t, d), Implies(allowable, Implies(positiveProduct, chain))))))));
    }

    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Fin(Formula n) => Call("Fin", n);
    private static Formula Mat(Formula m, Formula n) =>
        Call("Matrix", Fin(m), Fin(n), Seq(Mathbb, Grp(F.Id("R"))));
    private static Formula Dimensions(Formula t) => Seq(Fin(Add(t, Num(1))), To, Sp, Nat());
    private static Formula At(Formula f, Formula i) => Seq(f, Open, i, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, type, body);
    private static Formula ExistsVar(string name, Formula type, Formula body) =>
        Bind(FormulaQuantifier.Exists, name, type, body);
    private static Formula Bind(FormulaQuantifier q, string name, Formula type, Formula body) =>
        new Formula.BindMany(q, [new Formula.BoundVariable(FormulaIdentifier.Create(name), type)], body);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Member(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Less(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
}
