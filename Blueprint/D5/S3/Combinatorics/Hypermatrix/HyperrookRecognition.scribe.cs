using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hypermatrix;

internal sealed class HyperrookRecognitionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hypermatrix/HyperrookRecognition.";
    private static readonly LibraryNoteRef KoprowskiLewis =
        LibraryNoteRef.Create("D5/L/Combinatorics/koprowski2026enumeration");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A two-face binary array belongs to the simultaneous permutation orbit precisely when its two faces satisfy rook occupancy and the labeled row arcs form a spanning directed path. Acyclicity and a single full-rank test give equivalent criteria.",
        H("Intrinsic recognition of hyperrook placements"),
        Blocks(
            Describe.Lean(DescribeId.Create("face-matrix"),
                DeclarationHandle.Create(Prefix + "FaceMatrix"), H("Interpreting a binary face"),
                StatementSource.FromAuthor(FaceMatrixStatement()), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The conversion keeps the row and column indices and interprets true as one and false as zero in the target type."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("labeled-path"),
                DeclarationHandle.Create(Prefix + "LabeledPath"), H("A spanning path with its column labels"),
                StatementSource.FromAuthor(LabeledPathStatement()), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The row bijection lists every row in path order. The label bijection lists every original column in that order. At step j, castSucc and succ give the consecutive row indices j and j + 1 in Fin(k + 1)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hyperrook-recognition"),
                DeclarationHandle.Create(Prefix + "result"), H("The permutation orbit, row path and incidence rank"),
                StatementSource.FromAuthor(Statement()), AssessedProvenance.FromRepo(KoprowskiLewis),
                Blocks(
                    Paragraph(Text("A binary face has rows Fin(k + 1) and columns Fin(k). Occupied means exactly one true entry per column and at most one per row. For each column, Edge goes from the row of its front entry to the row of its back entry. The same-row case is a loop, and TransGen counts it as a nonempty cycle.")),
                    Paragraph(Text("The standard front and back columns occupy rows j.castSucc and j.succ. The matrix action on both faces is left multiplication by the row permutation matrix and right multiplication by the transpose of the column permutation matrix. With m at row r and column j equal to one precisely when r is the image of j, the occupied cells move to rows σ(j.castSucc) and σ(j.succ) in column τ(j). This is the action in Definition 4.2 and Lemma 4.7 of the arXiv edition.")),
                    Paragraph(Text("Each occupied row supplies at most one incoming and one outgoing arc. The front face omits one row, so under acyclicity the endpoint equivalence shows that the row graph has one component. Its consecutive row order exhausts the carrier. The label of each consecutive arc is determined by its front cell, and these labels exhaust the original columns. The resulting row and column bijections reconstruct both faces entry by entry.")),
                    Paragraph(Text("The transpose of the face difference takes a row function x to the function assigning x(a(j)) − x(b(j)) to column j. Its kernel is the space of functions on weak components, so rank-nullity gives full column rank exactly when there is one component. A vertex on a cycle cannot lie in the same component as the row without an outgoing arc. Reachability back to that vertex is preserved across each arc by uniqueness of the outgoing neighbor.")),
                    Paragraph(Text("The field is arbitrary, including characteristic two. The same theorem includes the empty-column case with a single row, a spanning path of length zero and rank zero."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("koprowski-lewis-hyperrook-recognition"), ResolutionKind.Proved)))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] arguments) => new Formula.Apply(Named(name), [.. arguments]);
    private static Formula Parens(Formula value) => Seq(Open, value, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);

    private static Formula FaceMatrixStatement()
    {
        var k = F.Id("k");
        var field = F.Id("K");
        var face = F.Id("A");
        var row = F.Id("r");
        var column = F.Id("j");
        var rows = Call("Fin", new Formula.Binary(k, FormulaBinaryOperator.Add, D(1)));
        var columns = Call("Fin", k);
        var entry = new Formula.Apply(face, [row, column]);
        var converted = new Formula.Apply(Call("FaceMatrix", field, face), [row, column]);
        var value = Seq(Begin, Grp(F.Id("cases")),
            Seq(D(1), Amp, Eq(entry, Named("true"))),
            RowBreak, Seq(D(0), Amp, Eq(entry, Named("false"))),
            End, Grp(F.Id("cases")));

        return Disp(All("k", Seq(Mathbb, Grp(F.Id("N"))),
            All("K", Named("Type"), Seq(OpenBracket, Call("Zero", field), CloseBracket, Sp,
                OpenBracket, Call("One", field), CloseBracket, Comma, Sp,
                All("A", Call("Matrix", rows, columns, Named("Bool")),
                    All("r", rows, All("j", columns, Eq(converted, value))))))));
    }

    private static Formula LabeledPathStatement()
    {
        var k = F.Id("k");
        var tensor = F.Id("T");
        var step = F.Id("j");
        var rows = Call("Fin", new Formula.Binary(k, FormulaBinaryOperator.Add, D(1)));
        var columns = Call("Fin", k);
        var rowOrder = F.Id("p");
        var labelOrder = F.Id("q");
        var source = new Formula.Apply(rowOrder, [Call("castSucc", step)]);
        var target = new Formula.Apply(rowOrder, [Call("succ", step)]);
        var label = new Formula.Apply(labelOrder, [step]);
        var front = new Formula.Apply(Seq(tensor, Dot, D(1)), [source, label]);
        var back = new Formula.Apply(Seq(tensor, Dot, D(2)), [target, label]);
        var path = Some("p", Call("Equiv", rows, rows), Some("q", Call("Equiv", columns, columns),
            All("j", columns, And(Eq(front, Named("true")), Eq(back, Named("true"))))));

        return Disp(All("k", Seq(Mathbb, Grp(F.Id("N"))),
            All("T", Call("BinaryFaces", k), Iff(Call("LabeledPath", tensor), Parens(path)))));
    }

    private static Formula Statement()
    {
        var k = F.Id("k");
        var field = F.Id("K");
        var tensor = F.Id("T");
        var row = F.Id("r");
        var rows = Call("Fin", new Formula.Binary(k, FormulaBinaryOperator.Add, D(1)));
        var front = Seq(tensor, Dot, D(1));
        var back = Seq(tensor, Dot, D(2));
        var orbit = Call("MatrixOrbit", field, tensor);
        var difference = new Formula.Binary(Call("FaceMatrix", field, front),
            FormulaBinaryOperator.Subtract, Call("FaceMatrix", field, back));
        var acyclic = All("r", rows,
            Seq(Neg, Sp, Call("TransGen", Parens(Call("Edge", tensor)), row, row)));
        var path = Call("LabeledPath", tensor);
        var rank = Eq(Call("rank", Parens(difference)), k);
        Formula OccupancyAnd(Formula condition) =>
            And(Call("Occupied", front), And(Call("Occupied", back), Parens(condition)));

        return Disp(All("k", Seq(Mathbb, Grp(F.Id("N"))),
            All("K", Named("Type"), All("inst", Call("Field", field),
                All("T", Call("BinaryFaces", k),
                    And(Parens(Iff(orbit, OccupancyAnd(acyclic))),
                        And(Parens(Iff(orbit, OccupancyAnd(path))),
                            Parens(Iff(orbit, OccupancyAnd(rank))))))))));
    }
}
