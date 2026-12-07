using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class MandalMannaDQQuotientDeterminantDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/SpectralGraph/MandalMannaDQQuotientDeterminant.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Eigenstructure/mandalmanna2026distance");
    private static readonly LibraryNoteRef Question =
        LibraryNoteRef.Create("D5/L/QuadraticForms/mannamandaltura2026cographdqdeterminant");

    public DocumentDefinition Create()
    {
        var n = V("n");
        var i = V("i");
        var j = V("j");
        var a = V("a");
        var t = V("T");
        var b = V("b");
        var r = V("r");
        var d = V("d");
        var s = V("s");
        var w = V("w");
        var vi = Val(i);
        var vj = Val(j);
        var next = Add(i, D(1));
        var c = C("c", i);
        var words = Arrow(Fin(n), Op("Bool"));
        var ai = App(a, i);
        var ar = Arrow(Nat, V("R"));

        return DocumentDefinition.Create(ScribeNode.Create(
            "The C-graph signless distance quotient determinant reduces to weighted path matchings.",
            H("The C-graph distance signless Laplacian quotient determinant"),
            Blocks(
                Def("c", "Within-block distance",
                    All("i", Nat, Equal(c, Cases(Equal(C("mod", i, D(2)), D(0)), D(1), D(2)))),
                    "Zero-based even indices correspond to the source's odd blocks.", AssessedProvenance.FromLiterature(Source)),
                Def("r", "Distance to earlier blocks",
                    All("i", Nat, Equal(C("r", i), Subtract(D(3), c))),
                    "The distance between distinct blocks is the value at the later index.", AssessedProvenance.FromLiterature(Source)),
                Def("blockSizes", "Block sizes on natural indices",
                    All("n", Nat, All("a", Arrow(Fin(n), Nat), All("i", Nat,
                        Equal(C("blockSizes", a, i),
                            Cases(Less(i, n), App(a, C("index", i)), D(0)))))),
                    "Within range, index(i) is the element of Fin n with value i."),
                Def("transmission", "Transmission from block distances",
                    All("n", Nat, All("a", Arrow(Nat, Nat), All("i", Nat,
                        Equal(C("transmission", n, a, i),
                            Add(Multiply(Subtract(Cast(ai, Rat), D(1)), c),
                                Fold(Sum, "j", Nat, Less(j, n),
                                    Cases(Equal(i, j), D(0),
                                        Multiply(Cast(App(a, j), Rat), C("r", C("max", i, j)))))))))),
                    "The within-block contribution omits the chosen vertex. Each other block contributes its size times the cross-block distance.", AssessedProvenance.FromRepo(Source)),
                Def("quotient", "Quotient matrix entries",
                    All("n", Nat, SizesAndTransmissions(All("i", Fin(n), All("j", Fin(n),
                        Equal(C("quotient", n, a, t, i, j), Constant(Cases(Equal(i, j),
                            Add(App(t, vi), Multiply(Subtract(Cast(App(a, vi), Rat), D(1)), C("c", vi))),
                            Multiply(Cast(App(a, vj), Rat), C("r", C("max", vi, vj)))))))))),
                    "Theorem 4.3 gives these entries. The factor on an off-diagonal entry is the size of its column block.", AssessedProvenance.FromLiterature(Source)),
                Def("normalizedDiagonal", "Column-normalized diagonal",
                    SizesAndTransmissions(All("i", Nat,
                        Equal(C("normalizedDiagonal", a, t, i),
                            Subtract(Multiply(Add(Subtract(Op("X"), Constant(App(t, i))), Constant(c)),
                                Constant(Power(Cast(ai, Rat), Seq(Minus, D(1))))), Constant(c))))),
                    "Inverse is the total rational inverse. The determinant identity applies it only at positive block sizes."),
                Describe.Lean(DescribeId.Create("cograph-dq-dense"),
                    DeclarationHandle.Create(Owner + "dense"), H("Column-normalized symmetric matrix"),
                    StatementSource.FromAuthor(Disp(DenseFormula())), AssessedProvenance.FromRepo(Source),
                    Blocks(Paragraph(Text("The diagonal is b(i). Each off-diagonal entry is minus the later-index weight."))),
                    DescribeRole.Definition),
                Def("diagonalWeight", "Diagonal after adjacent differences",
                    Ring(All("n", Nat, All("b", ar, All("r", ar, All("i", Nat,
                        Equal(C("diagonalWeight", n, b, r, i),
                            Cases(Less(next, n), Add(Add(App(b, i), App(b, next)),
                                Multiply(D(2), App(r, next))), App(b, i)))))))),
                    "The last diagonal is b at the last vertex."),
                Def("edgeWeight", "Entry on a path edge",
                    Ring(All("b", ar, All("r", ar, All("i", Nat,
                        Equal(C("edgeWeight", b, r, i), Subtract(Seq(Minus, App(b, next)), App(r, next))))))),
                    "This is the symmetric off-diagonal entry between chronological vertices i and i + 1."),
                Def("pathMatching", "Admissible edge bits",
                    All("n", Nat, All("w", words,
                        IffF(C("pathMatching", w), And(
                            All("i", Fin(n), Imp(Equal(Add(vi, D(1)), n), Equal(App(w, i), Op("false")))),
                            All("i", Fin(n), All("j", Fin(n), Imp(Equal(Add(vi, D(1)), vj),
                                Group(Seq(Equal(App(w, i), Op("false")), Sp, Lor, Sp, Equal(App(w, j), Op("false"))))))))))),
                    "Bit i selects the edge from reverse vertex i to reverse vertex i + 1. The last bit is false and consecutive true bits would share a vertex."),
                Def("matchingWeight", "Weight of an edge-bit word",
                    Ring(All("n", Nat, All("d", ar, All("s", ar, All("w", words,
                        Equal(C("matchingWeight", d, s, w), Multiply(
                            Group(Fold(Prod, "i", Fin(n), Equal(App(w, i), Op("true")),
                                Group(Seq(Minus, Power(App(s, Subtract(Subtract(n, D(2)), vi)), D(2)))))),
                            Group(Fold(Prod, "i", Fin(n),
                                And(Equal(App(w, i), Op("false")), Equal(Previous(w, i), Op("false"))),
                                App(d, Subtract(Subtract(n, D(1)), vi))))))))))),
                    "Previous is false at reverse index zero and otherwise is the bit at the preceding reverse index. Index subtraction is on natural numbers. An admissible word has one factor per chosen edge and one per uncovered vertex."),
                Def("matchingSum", "Sum over path matchings",
                    Ring(All("n", Nat, All("d", ar, All("s", ar,
                        Equal(C("matchingSum", n, d, s),
                            Fold(Sum, "w", words, C("pathMatching", w), C("matchingWeight", d, s, w))))))),
                    "Each matching is counted once. An empty product is one."),
                Def("continuant", "Continuant on chronological prefixes",
                    Ring(All("d", ar, All("s", ar, new Formula.Aligned([
                        Equal(C("continuant", d, s, D(0)), D(1)),
                        Equal(C("continuant", d, s, D(1)), App(d, D(0))),
                        All("i", Nat, Equal(C("continuant", d, s, Add(i, D(2))),
                            Subtract(Multiply(App(d, next), C("continuant", d, s, next)),
                                Multiply(Power(App(s, i), D(2)), C("continuant", d, s, i)))))
                    ])))),
                    "The weights are fixed when passing to shorter prefixes."),
                AlgebraTheorem("dense_det_eq_tridiagonal", "Adjacent differences preserve the determinant",
                    "Taking the adjacent row differences and the corresponding column differences gives the tridiagonal matrix with diagonalWeight and edgeWeight. Each difference matrix has determinant one."),
                AlgebraTheorem("tridiagonal_det_eq_matchingSum", "Tridiagonal determinant as a matching sum",
                    "For any commutative ring, expand along the last vertex. Its unmatched and matched cases give the weighted path-matching sum, including empty and singleton paths."),
                AlgebraTheorem("matchingSum_eq_continuant", "Matching sum as a continuant",
                    "With both weight sequences fixed, the matching sum has the same initial values and two-step recurrence as the continuant."),
                Theorem("quotient_det_matching", "Expansion for arbitrary rational transmissions",
                    All("n", Nat, SizesAndTransmissions(Imp(
                        All("i", Nat, Imp(Less(i, n), Less(D(0), ai))),
                        Identity(n, a, a, t, finiteSizes: false)))),
                    Source, null,
                    "The identity is in the polynomial ring over the rationals. Here X is its indeterminate, C embeds a rational as a constant polynomial, and I is the identity matrix. Column scaling makes the matrix symmetric with off-diagonal entry minus the distance at the later index. Subtract each next row from its predecessor and perform the corresponding column differences, leaving the last row and column unchanged. Both operations have determinant one and yield the stated diagonal and edge weights.",
                    "Expanding the tridiagonal determinant gives the continuant step. A path matching either leaves the final vertex uncovered or joins it to its predecessor. Those disjoint cases give the same step and the same empty and singleton values."),
                Theorem("result", "Expansion for the connected C-graph quotient",
                    All("n", Nat, Imp(Seq(D(2), Sp, Leq, Sp, n), Imp(C("Even", n),
                        All("a", Arrow(Fin(n), Nat), Imp(
                            All("i", Fin(n), Less(D(0), ai)),
                            Let("A", C("blockSizes", a), Let("T", C("transmission", n, V("A")),
                                Identity(n, V("A"), a, t, finiteSizes: true)))))))),
                    Question,
                    new OpenProblemResolutionClaim(ProblemSlugRef.Create("mandal-manna-dq-quotient-determinant"), ResolutionKind.Proved),
                    "Open Problem 14.6 asks for a closed form for the distance signless Laplacian quotient determinant. For even order at least two, use the positive chronological block sizes and their actual transmissions. The product of the block sizes scales the weighted path-matching sum, and that sum is also the continuant.")
            ), []));
    }

    private static DocumentBlock Def(string declaration, string title, Formula formula, string prose,
        AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create("cograph-dq-" + declaration.ToLowerInvariant()),
            DeclarationHandle.Create(Owner + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
            provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock AlgebraTheorem(string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create("cograph-dq-" + declaration.Replace("_", "-").ToLowerInvariant()),
            DeclarationHandle.Create(Owner + declaration), H(title), StatementSource.FromAuthor(Disp(AlgebraFormula(declaration))),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    private static Formula DenseFormula()
    {
        Formula n = V("n"), b = V("b"), r = V("r"), i = V("i"), j = V("j");
        var ar = Arrow(Nat, V("R"));
        var entry = Cases(Equal(i, j), App(b, Val(i)), Seq(Minus, App(r, C("max", Val(i), Val(j)))));
        return Ring(All("n", Nat, All("b", ar, All("r", ar, All("i", Fin(n), All("j", Fin(n),
            Equal(C("dense", n, b, r, i, j), entry)))))));
    }

    private static Formula AlgebraFormula(string declaration)
    {
        Formula n = V("n"), b = V("b"), r = V("r"), d = V("d"), s = V("s");
        var ar = Arrow(Nat, V("R"));
        var dense = Equal(C("det", C("dense", n, b, r)), C("det", C("tridiagonal", n,
            C("diagonalWeight", n, b, r), C("edgeWeight", b, r))));
        var matching = C("matchingSum", n, d, s);
        return declaration switch
        {
            "dense_det_eq_tridiagonal" => Ring(All("n", Nat, All("b", ar, All("r", ar, dense)))),
            "tridiagonal_det_eq_matchingSum" => Ring(All("n", Nat, All("d", ar, All("s", ar,
                Equal(C("det", C("tridiagonal", n, d, s)), matching))))),
            "matchingSum_eq_continuant" => Ring(All("n", Nat, All("d", ar, All("s", ar,
                Equal(matching, C("continuant", d, s, n)))))),
            _ => throw new System.ArgumentOutOfRangeException(nameof(declaration))
        };
    }

    private static DocumentBlock Theorem(string declaration, string title, Formula formula,
        LibraryNoteRef source, OpenProblemResolutionClaim? resolution, params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create("cograph-dq-" + declaration.Replace("_", "-")),
            DeclarationHandle.Create(Owner + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(source),
            Blocks([.. paragraphs.Select(prose => Paragraph(Text(prose)))]), DescribeRole.Theorem, openProblemResolutionClaim: resolution);

    private static Formula Identity(Formula n, Formula sizes, Formula original, Formula t, bool finiteSizes)
    {
        var b = V("b");
        var d = V("d");
        var s = V("s");
        var i = V("i");
        var matching = C("matchingSum", n, d, s);
        var sizeProduct = Fold(Prod, "i", Fin(n), null,
            Constant(Cast(App(original, finiteSizes ? i : Val(i)), Rat)));
        var characteristic = C("det", Subtract(Seq(Op("X"), Sp, Cdot, Sp, Op("I")),
            C("quotient", n, sizes, t)));
        var distances = Seq(LambdaLower, Sp, i, Colon, Sp, Nat, Mapsto, Sp, Constant(C("r", i)));
        return Let("b", C("normalizedDiagonal", sizes, t),
            Let("d", C("diagonalWeight", n, b, distances),
                Let("s", C("edgeWeight", b, distances),
                    And(Equal(characteristic, Multiply(Group(sizeProduct), matching)),
                        Equal(matching, C("continuant", d, s, n))))));
    }

    private static Formula Nat { get; } = Seq(Mathbb, Grp(V("N")));
    private static Formula Rat { get; } = Seq(Mathbb, Grp(V("Q")));
    private static Formula V(string name) => F.Id(name);
    private static Formula Op(string name) => Seq(Operatorname, Grp(V(name)));
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula C(string name, params Formula[] args) => App(Op(name), args);
    private static Formula Fin(Formula n) => C("Fin", n);
    private static Formula Constant(Formula x) => C("C", x);
    private static Formula Val(Formula x) => Seq(x, Dot, Op("val"));
    private static Formula Arrow(Formula from, Formula to) => new Formula.TypeArrow(from, to);
    private static Formula Less(Formula a, Formula b) => Seq(a, Sp, Lt, Sp, b);
    private static Formula Cast(Formula a, Formula type) => Seq(Open, a, Colon, Sp, type, Close);
    private static Formula Power(Formula a, Formula k) => new Formula.Power(a, k);
    private static Formula Group(Formula a) => Seq(Open, a, Close);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Group(a), FormulaLogicOperator.And, Group(b));
    private static Formula IffF(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Group(a), FormulaLogicOperator.Implies, b);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, V(name), Colon, Sp, type, Comma, Sp, body);
    private static Formula Let(string name, Formula value, Formula body) =>
        Seq(Op("let"), Sp, V(name), Sp, Colon, Eq, Sp, value, Sp, Op("in"), Sp, body);
    private static Formula Ring(Formula body) =>
        All("R", Op("Type"), Seq(OpenBracket, C("CommRing", V("R")), CloseBracket, Sp, body));
    private static Formula SizesAndTransmissions(Formula body) =>
        All("a", Arrow(Nat, Nat), All("T", Arrow(Nat, Rat), body));
    private static Formula Cases(Formula condition, Formula yes, Formula no) =>
        Seq(Open, Op("if"), Sp, condition, Sp, Op("then"), Sp, yes, Sp, Op("else"), Sp, no, Close);
    private static Formula Fold(Formula op, string variable, Formula type, Formula? condition, Formula term) =>
        Seq(new Formula.Subscript(op, condition is null
            ? Seq(V(variable), Colon, Sp, type)
            : Seq(V(variable), Colon, Sp, type, Comma, Sp, condition)), Sp, term);
    private static Formula Previous(Formula w, Formula i) => C("previousBit", Op("false"), w, i);
}
