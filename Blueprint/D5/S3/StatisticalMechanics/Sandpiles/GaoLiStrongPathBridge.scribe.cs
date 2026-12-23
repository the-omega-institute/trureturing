using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.Sandpiles;

internal sealed class GaoLiStrongPathBridgeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathBridge";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/FiniteGroups/gaoli2020sandpileidentity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strong path adjacency, exact integer sink equations and total-mass annihilation.", H("Strong path grids and reduced integer Laplacians"),
        Blocks(
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-king-graph"),
                DeclarationHandle.Create(Module + ".kingGraph"),
                H("kingGraph"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-king-graph-adj"),
                DeclarationHandle.Create(Module + ".kingGraph_adj"),
                H("kingGraph adj"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Two distinct pairs are adjacent exactly when both absolute coordinate differences are at most one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-laplacian"),
                DeclarationHandle.Create(Module + ".laplacian"),
                H("laplacian"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-maximal-stable"),
                DeclarationHandle.Create(Module + ".maximalStable"),
                H("maximalStable"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-reduced-laplacian"),
                DeclarationHandle.Create(Module + ".reducedLaplacian"),
                H("reducedLaplacian"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-maximal-identity-at"),
                DeclarationHandle.Create(Module + ".maximalIdentityAt"),
                H("Integer-image condition at a sink"), StatementSource.FromAuthor(Disp(MaximalIdentityAtFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Delete the row and column of the sink from the full degree-minus-adjacency integer Laplacian. The degree-minus-one vector on every remaining vertex belongs to the image over the integers. The literature supplies the recurrence of maximal stable configurations and the uniqueness of the recurrent representative of the zero class."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-cmip"),
                DeclarationHandle.Create(Module + ".CMIP"),
                H("CMIP"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The integer-image condition holds for every possible sink."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-conjecture62"),
                DeclarationHandle.Create(Module + ".conjecture62"),
                H("Conjecture 6.2"), StatementSource.FromAuthor(Disp(Equivalence(Local("conjecture"), ClaimProposition()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The ordered strong path grids have complete maximal identity precisely at width two and length two or length congruent to one modulo three."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-closed-path"),
                DeclarationHandle.Create(Module + ".closedPath"),
                H("closedPath"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-path-weight"),
                DeclarationHandle.Create(Module + ".pathWeight"),
                H("pathWeight"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-path-neighbors"),
                DeclarationHandle.Create(Module + ".path_neighbors"),
                H("path neighbors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-path-weight-eq"),
                DeclarationHandle.Create(Module + ".pathWeight_eq"),
                H("pathWeight eq"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-closed-neighbors-king-graph"),
                DeclarationHandle.Create(Module + ".closedNeighbors_kingGraph"),
                H("closedNeighbors kingGraph"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-degree-add-one-king-graph"),
                DeclarationHandle.Create(Module + ".degree_add_one_kingGraph"),
                H("degree add one kingGraph"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-laplacian-apply"),
                DeclarationHandle.Create(Module + ".laplacian_apply"),
                H("laplacian apply"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-maximal-stable-eq"),
                DeclarationHandle.Create(Module + ".maximalStable_eq"),
                H("maximalStable eq"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-mass"),
                DeclarationHandle.Create(Module + ".mass"),
                H("mass"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-sum-path-weight"),
                DeclarationHandle.Create(Module + ".sum_pathWeight"),
                H("sum pathWeight"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-mass-eq"),
                DeclarationHandle.Create(Module + ".mass_eq"),
                H("mass eq"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-spike"),
                DeclarationHandle.Create(Module + ".spike"),
                H("spike"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-sum-laplacian-eq-zero"),
                DeclarationHandle.Create(Module + ".sum_laplacian_eq_zero"),
                H("sum laplacian eq zero"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-maximal-identity-at-iff-grounded"),
                DeclarationHandle.Create(Module + ".maximalIdentityAt_iff_grounded"),
                H("maximalIdentityAt iff grounded"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-maximal-identity-at-iff-full"),
                DeclarationHandle.Create(Module + ".maximalIdentityAt_iff_full"),
                H("maximalIdentityAt iff full"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Strong path adjacency, exact integer sink equations and total-mass annihilation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-mass-vertex-difference-mem-range"),
                DeclarationHandle.Create(Module + ".mass_vertex_difference_mem_range"),
                H("mass vertex difference mem range"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The repository's full-Laplacian formulation uses a difference of sink solutions to realize the total mass times a vertex difference. This is the compatibility argument of Gao and Li, Section 4, Lemma 4.1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-mass-annihilation"),
                DeclarationHandle.Create(Module + ".mass_annihilation"),
                H("mass annihilation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The total mass sends each zero-sum integer vector into the full Laplacian image. This formalizes the annihilation argument following Gao and Li's Lemma 4.1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaolistrongpathbridge-mass-annihilation-reduced"),
                DeclarationHandle.Create(Module + ".mass_annihilation_reduced"),
                H("mass annihilation reduced"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Grounding at the sink transports the full-Laplacian result to the reduced integer Laplacian. This gives the critical-group annihilator from the discussion following Gao and Li's Lemma 4.1."))),
                DescribeRole.Theorem))));
    private static Formula MaximalIdentityAtFormula()
    {
        Formula i = X("i"), j = X("j"), s = X("s"), f = X("f"), v = X("v"), w = X("w");
        Formula vertices = VertexType(i, j);
        Formula nonSink = Seq(OpenBrace, v, Colon, Sp, vertices, Sp, Slash, Slash, Sp,
            NotEqual(v, s), CloseBrace);
        Formula graph = LocalCall("kingGraph", i, j);
        Formula Value(Formula x) => At(Qualified("Subtype", "val"), x);
        Formula laplacianEntry = At(Qualified("SimpleGraph", "lapMatrix"), Integers(), graph,
            Value(v), Value(w));
        Formula degree = At(Qualified("SimpleGraph", "degree"), graph, Value(v));
        Formula image = SumOver("w", nonSink, Multiply(laplacianEntry, At(f, w)));
        Formula condition = Some("f", new Formula.TypeArrow(nonSink, Integers()),
            All("v", nonSink, Equal(image, Subtract(CastInteger(degree), Typed(D(1), Integers())))));
        return All("i", Naturals(), All("j", Naturals(), All("s", vertices,
            Equivalence(LocalCall("maximalIdentityAt", i, j, s), condition))));
    }

    private static Formula ClaimProposition()
    {
        Formula i = X("i"), j = X("j"), s = X("s");
        Formula length = new Formula.Logic(Equal(j, D(2)), FormulaLogicOperator.Or,
            Equal(At(Qualified("Nat", "mod"), j, D(3)), D(1)));
        return All("i", Naturals(), All("j", Naturals(),
            Implication(LE(D(2), i), Implication(LE(i, j),
                Equivalence(All("s", VertexType(i, j), LocalCall("maximalIdentityAt", i, j, s)),
                    Conjunction(Equal(i, D(2)), length))))));
    }

    private static Formula X(string name) => F.Id(name);
    private static Formula Naturals() => Seq(Mathbb, Grp(X("N")));
    private static Formula Integers() => Seq(Mathbb, Grp(X("Z")));
    private static Formula Named(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Qualified(params string[] names) =>
        names.Select(Named).Aggregate((left, right) => Seq(left, Dot, right));
    private static Formula Local(string name) => Named(name);
    private static Formula LocalCall(string name, params Formula[] arguments) => At(Local(name), arguments);
    private static Formula At(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Typed(Formula value, Formula type) => Parenthesized(Seq(value, Colon, Sp, type));
    private static Formula CastInteger(Formula value) => Typed(At(Qualified("Nat", "cast"), value), Integers());
    private static Formula FinOf(Formula size) => At(Qualified("Fin"), size);
    private static Formula VertexType(Formula i, Formula j) =>
        Seq(FinOf(i), Sp, Times, Sp, FinOf(j));
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Typed(X(name), type), Comma, Sp, Parenthesized(body));
    private static Formula Some(string name, Formula type, Formula body) =>
        Seq(Exists, Sp, Typed(X(name), type), Comma, Sp, Parenthesized(body));
    private static Formula SumOver(string name, Formula type, Formula body) =>
        Seq(new Formula.Subscript(Sum, Seq(X(name), Colon, Sp, type)), Sp, Parenthesized(body));
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula NotEqual(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula LE(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Equivalence(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Iff, Parenthesized(right));
    private static Formula Implication(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, Parenthesized(right));
    private static Formula Conjunction(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.And, Parenthesized(right));
    private static Formula Multiply(Formula left, Formula right) =>
        new Formula.Binary(Parenthesized(left), FormulaBinaryOperator.Multiply, Parenthesized(right));
    private static Formula Subtract(Formula left, Formula right) =>
        new Formula.Binary(Parenthesized(left), FormulaBinaryOperator.Subtract, Parenthesized(right));
}
