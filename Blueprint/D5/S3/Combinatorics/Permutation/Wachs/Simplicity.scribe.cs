using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Wachs;

internal sealed class SimplicityDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Permutation/Wachs/Simplicity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/brentisentinelli2024wachs");
    private static Formula M => F.Id("m");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordinary and signed even Wachs polytopes are simple in their original window coordinates.",
        H("Simplicity of the even Wachs polytopes"),
        Blocks(
            Paragraph(Text("The ordinary family consists of windows of length 2m in the symmetric group. "
                + "The signed family uses the positive-position windows of permutations of the nonzero signed integers of absolute value at most 2m that commute with negation. "
                + "In both cases the inverse positions of each positive pair of consecutive values "
                + "must be adjacent in the original integer order. For each position pair, the invertible coordinate map "
                + "takes its mean and its second entry minus its first entry. Its inverse subtracts or adds half "
                + "the difference to the mean. The mean weights are 3/2, 7/2, and so on up to 2m minus 1/2. "
                + "The two results concern Conjectures 6.3 and 6.4 of the cited arXiv version.")),
            Theorem("wachs-one-face", "edgeAt_iff_incident_oneFace", "Incident one-dimensional faces",
                FaceFormula(),
                "Here val sends the edge subtype to its underlying subset. The open segment condition "
                + "says that when an interior point of a segment in the hull belongs to the face, "
                + "both endpoints belong to it. The affine dimension is the real rank of the "
                + "direction of the affine span."),
            Theorem("ordinary-wachs-simplicity", "ordinary_original", "The ordinary even Wachs hull",
                EndpointFormula(false),
                "Use P for the ordinary window hull, G for its generators, and T for its pair "
                + "mean and difference map. A is the set of all permutations of the block means "
                + "and C is the set of all difference sign vectors. The invertible map sends all "
                + "vertices onto the full product. The mean orbit contributes m minus one axes "
                + "and the cube contributes m axes through each vertex. For m = 1 the ordinary hull is a segment, "
                + "with its whole hull as the unique incident one-dimensional face."),
            Theorem("signed-wachs-simplicity", "signed_original", "The signed even Wachs hull",
                EndpointFormula(true),
                "Use P for the convex hull of the signed generators G and T for the signed pair "
                + "map. A is the signed permutation orbit of the positive block weights and C "
                + "is the set of cube corners. The smallest-mean sign flip adds one axis to the "
                + "adjacent-swap axes. Together with the cube axes this gives degree twice m. For m = 1 "
                + "the signed hull has intrinsic dimension two."))));

    private static DocumentBlock Theorem(string id, string name, string title, Formula statement,
        string prose) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Root + name), H(title),
        StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source),
        Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    private static Formula EndpointFormula(bool signed)
    {
        var p = Call("P", M);
        var v = F.Id("v");
        var vertices = Call("extremePoints", p);
        var edge = Call("EdgeAt", p, v);
        var twice = Seq(D(2), M);
        var degree = signed ? twice : new Formula.Binary(twice, FormulaBinaryOperator.Subtract, D(1));
        var window = Call(signed ? "SignedWindow" : "OrdinaryWindow", M);
        var incidence = All("v", window, Imp(Member(v, vertices),
            And(Call("Finite", edge), Equal(Call("card", edge), degree))));
        return All("m", Seq(Mathbb, Grp(F.Id("N"))),
            Imp(Seq(D(0), Lt, M), And(
                Equal(vertices, Call("G", M)),
                And(Equal(Call("image", Call("T", M), vertices), Seq(Call("A", M), Times, Sp, Call("C", M))),
                    And(Equal(Call("affdim", p), degree), And(Call("IsSimple", p), incidence))))));
    }

    private static Formula FaceFormula()
    {
        var e = F.Id("E");
        var p = F.Id("P");
        var f = F.Id("F");
        var v = F.Id("v");
        var x = F.Id("x");
        var y = F.Id("y");
        var z = F.Id("z");
        var segment = All("x", e, Imp(Member(x, p),
            All("y", e, Imp(Member(y, p),
                All("z", e, Imp(Member(z, f), Imp(Member(z, Call("openSegment", x, y)),
                    And(Member(x, f), Member(y, f)))))))));
        var unique = Seq(Exists, Bang, Sp, F.Id("s"), Colon, Call("EdgeAt", p, v),
            Comma, Equal(Call("val", F.Id("s")), f));
        var condition = And(Member(v, f), And(Call("Convex", f),
            And(Seq(f, Subseteq, Sp, p), And(segment, Equal(Call("affdim", f), D(1))))));
        var assertion = All("P", Call("Set", e), All("F", Call("Set", e),
            All("v", e, new Formula.Logic(Paren(unique), FormulaLogicOperator.Iff, Paren(condition)))));
        var real = Seq(Mathbb, Grp(F.Id("R")));
        return All("E", F.Id("Type"), Seq(
            OpenBracket, Call("AddCommGroup", e), CloseBracket, Sp,
            OpenBracket, Call("Module", real, e), CloseBracket, Sp, assertion));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Paren(Formula x) => Seq(Open, x, Close);
    private static Formula Member(Formula x, Formula set) => Seq(x, InMacro, Sp, set);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(Paren(a), FormulaLogicOperator.Implies, Paren(b));
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(Paren(a), FormulaLogicOperator.And, Paren(b));
}
