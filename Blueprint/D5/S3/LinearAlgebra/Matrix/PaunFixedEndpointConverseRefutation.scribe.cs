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
            Definition("paun-partition", "Partitions of the full index set", "Partition",
                PartitionFormula(), "Finpartition gives nonempty, pairwise disjoint blocks "
                    + "covering the full finite index set.", AssessedProvenance.FromRepo(Source)),
            Definition("paun-one-block", "The one-block partition", "oneBlock",
                OneBlockFormula(), "Here `h` is `(Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).ne_empty`. "
                    + "The premise `hm` makes `⟨0, hm⟩` an element of `Fin m`, so the full index set is nonempty.",
                AssessedProvenance.FromRepo(Source)),
            Definition("paun-row-allowable", "Nonnegative row-allowable matrices", "RowAllowable",
                AllowableFormula(), "Each row has a positive entry and every matrix entry is nonnegative.",
                AssessedProvenance.FromLiterature(Source)),
            Definition("paun-bracketed-positive", "Bracketed positivity", "BracketedPositive",
                BracketedFormula(), "The field parts contains the blocks of a partition.",
                AssessedProvenance.FromLiterature(Source)),
            Definition("paun-factors", "Factors with adjacent dimensions", "Factors",
                FactorsFormula(), "For i in Fin t, castSucc preserves its index value and succ "
                    + "advances it by one. Both indices lie in Fin (t + 1).",
                AssessedProvenance.FromRepo(Source)),
            Definition("paun-product", "Ordered product of the factors", "product",
                ProductFormula(), "The empty product is the square identity at d(0). The successor "
                    + "equation multiplies the first matrix by the ordered product of the tail.",
                AssessedProvenance.FromRepo(Source)),
            Definition("paun-partition-chain", "A chain with prescribed endpoints", "HasPartitionChain",
                ChainFormula(), "The family of partitions assigns a partition of the full index set "
                    + "to each of the t + 1 positions.", AssessedProvenance.FromLiterature(Source)),
            Definition("paun-fixed-endpoint-claim", "Necessity for Theorem 1.21", "claim",
                ClaimFormula(), "The left endpoint has a single block containing every row. "
                    + "The right endpoint uses Lean’s bottom partition ⊥, whose blocks are the "
                    + "singletons.", AssessedProvenance.FromLiterature(Source)),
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
                    ResolutionKind.Refuted,
                    [DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/PaunPartitionConverseRefutation.result")])))));

    private static DocumentBlock Definition(string id, string title, string name, Formula formula,
        string prose, AssessedProvenance provenance) => Describe.Lean(DescribeId.Create(id),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)), provenance,
        Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula PartitionFormula()
    {
        var m = F.Id("m");
        return All("m", Nat(), Equal(Call("Partition", m), Call("Finpartition",
            Typed(Field(F.Id("Finset"), "univ"), Call("Finset", Fin(m))))));
    }

    private static Formula OneBlockFormula()
    {
        var m = F.Id("m");
        var hm = F.Id("hm");
        var univ = Typed(Field(F.Id("Finset"), "univ"), Call("Finset", Fin(m)));
        var nonempty = NotEqual(univ, Emptyset);
        var indiscrete = new Formula.Apply(Field(F.Id("Finpartition"), "indiscrete"), [F.Id("h")]);
        return new Formula.Aligned([
            All("m", Nat(), All("hm", Less(Num(0), m),
                Equal(Typed(Call("oneBlock", hm), Call("Partition", m)), indiscrete))),
            Seq(F.Id("h"), Colon, Sp, nonempty),
        ]);
    }

    private static Formula AllowableFormula()
    {
        var m = F.Id("m");
        var n = F.Id("n");
        var a = F.Id("A");
        var i = F.Id("i");
        var j = F.Id("j");
        var entry = MatrixEntry(a, i, j);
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
        var rowSum = Seq(Sum, Underscore, Grp(Member(j, v)), Sp, MatrixEntry(a, i, j));
        var positiveRows = All("i", Fin(m), Implies(Member(i, u), Less(Num(0), rowSum)));
        var chosenBlock = ExistsVar("U", Call("Finset", Fin(m)),
            And(Member(u, Field(r, "parts")), positiveRows));
        return All("m", Nat(), All("n", Nat(), All("A", Mat(m, n),
            All("R", Call("Partition", m), All("C", Call("Partition", n),
                Iff(Call("BracketedPositive", a, r, c),
                    All("V", Call("Finset", Fin(n)),
                        Implies(Member(v, Field(c, "parts")), chosenBlock))))))));
    }

    private static Formula FactorsFormula()
    {
        var t = F.Id("t");
        var d = F.Id("d");
        var i = F.Id("i");
        var factor = Mat(At(d, Field(i, "castSucc")), At(d, Field(i, "succ")));
        return All("t", Nat(), All("d", Dimensions(t),
            Equal(Call("Factors", d), Dependent(i, Fin(t), factor))));
    }

    private static Formula ProductFormula()
    {
        var t = F.Id("t");
        var d = F.Id("d");
        var m = F.Id("M");
        var i = F.Id("i");
        var firstDimension = At(d, Num(0));
        var resultType = Mat(firstDimension, At(d, Last(t)));
        var tail = Call("product", Tail(d, i), Tail(m, i));
        return new Formula.Aligned([
            Seq(F.Id("product"), Colon, Sp, OpenBrace, t, Colon, Sp, Nat(), CloseBrace, Sp, To, Sp,
                Dependent(d, Dimensions(t), Seq(Call("Factors", d), To, resultType))),
            All("d", Dimensions(Num(0)), All("M", Call("Factors", d),
                Equal(Call("product", d, m), Typed(Num(1), Mat(firstDimension, firstDimension))))),
            All("t", Nat(), All("d", Dimensions(Add(t, Num(1))), All("M", Call("Factors", d),
                Equal(Call("product", d, m), Multiply(At(m, Num(0)), tail))))),
        ]);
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
            Call("BracketedPositive", At(m, i), At(delta, Field(i, "castSucc")),
                At(delta, Field(i, "succ"))));
        var partitions = ExistsVar("D", Dependent(i, Fin(Add(t, Num(1))), Call("Partition", At(d, i))),
            And(Equal(At(delta, Num(0)), r), And(Equal(At(delta, Last(t)), c), factorsPositive)));
        return All("t", Nat(), All("d", Dimensions(t), All("M", Call("Factors", d),
            All("R", Call("Partition", At(d, Num(0))), All("C", Call("Partition", At(d, Last(t))),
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
        var cols = At(d, Last(t));
        var positiveDimensions = All("i", Fin(Add(t, Num(1))), Less(Num(0), At(d, i)));
        var allowable = All("i", Fin(t), Call("RowAllowable", At(m, i)));
        var positiveProduct = All("i", Fin(rows), All("j", Fin(cols),
            Less(Num(0), MatrixEntry(Call("product", d, m), i, j))));
        var chain = Call("HasPartitionChain", m, Call("oneBlock", At(F.Id("hd"), Num(0))), Perp);
        return Iff(F.Id("claim"), All("t", Nat(), Implies(Le(Num(2), t),
            All("d", Dimensions(t), All("hd", positiveDimensions,
                All("M", Call("Factors", d), Implies(allowable, Implies(positiveProduct, chain))))))));
    }

    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Fin(Formula n) => Call("Fin", n);
    private static Formula Mat(Formula m, Formula n) =>
        Call("Matrix", Fin(m), Fin(n), Seq(Mathbb, Grp(F.Id("R"))));
    private static Formula Dimensions(Formula t) => Seq(Fin(Add(t, Num(1))), To, Sp, Nat());
    private static Formula At(Formula f, Formula i) => Seq(f, Open, i, Close);
    private static Formula Last(Formula t) => At(Field(F.Id("Fin"), "last"), t);
    private static Formula Field(Formula value, string name) => Seq(value, Dot, F.Id(name));
    private static Formula Typed(Formula value, Formula type) => Seq(Open, value, Colon, Sp, type, Close);
    private static Formula Dependent(Formula variable, Formula input, Formula output) =>
        Seq(Typed(variable, input), Sp, To, Sp, output);
    private static Formula Tail(Formula f, Formula i) =>
        Seq(Open, LambdaLower, Sp, i, Sp, Mapsto, Sp, At(f, Field(i, "succ")), Close);
    private static Formula MatrixEntry(Formula matrix, Formula i, Formula j) => Seq(matrix, Sp, i, Sp, j);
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
