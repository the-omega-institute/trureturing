using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Latin;

internal sealed class MaximalASMBoundaryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Latin/MaximalASMBoundary.";
    private static readonly LibraryNoteRef Fischer =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/fischer2018enumeration");
    private static readonly LibraryNoteRef Gangl =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/gangl2026alternating");
    private static readonly LibraryNoteRef ABF =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/ayyerbehrendfischer2020extreme");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Gangl's crop-and-rotate bijection preserves both weights on the maximal-boundary slice of Behrend's conjecture.",
        H("The maximal-boundary four-statistic identity"),
        Blocks(
            Paragraph(Text("Fischer Section 8 records Behrend's conjecture for the joint distribution of maximal left and right zero boundaries, the number of minus ones and inversion. Here the order n is positive and the prescribed sizes l and r sum to n minus one. Gangl Lemma 2.1 supplies the crop-and-rotate bijection and preservation of the number of minus ones. The additional result is inversion preservation and the resulting equality of exact joint fibers.")),
            Node("triangle-index", "Triangular support in source indices", "inTriangle_iff_oneBased",
                TriangleIndex(), "An AST has rows indexed by Fin n and zero-extended columns indexed by Fin (2n−1). InTriangle is the zero-based support condition. All positions outside it have integer entry zero.", AssessedProvenance.FromRepo(ABF)),
            Node("ast-source", "The source AST conditions", "isAST_iff_source",
                AstSource(), "AlternatingRows requires signed entries, alternating nonzero entries in rows and columns and unit row sums. TriangularSupport is zero extension and TopOne requires the first nonzero column entry to be one, wherever it exists. The redundant zero-or-one column-sum field follows from signed alternation and this topmost condition.", AssessedProvenance.FromRepo(ABF, Gangl)),
            Node("asm-source", "The source ASM conditions", "isASM_iff_source",
                AsmSource(), "The square carrier is Grid(n,n), with entries in the integers and indices in Fin n. Signed is membership in {−1,0,1}, Alternates compares consecutive nonzero entries and OneEndpoints means a nonempty line with first and last nonzero entries both one. Unit sums of signed alternating lines are equivalent to this endpoint condition.", AssessedProvenance.FromRepo(Gangl)),
            Node("asm-exact", "Exact matrix boundaries", "asm_exact_boundary",
                BoundaryExact(false), "ASMLeft and ASMRight respectively impose zeros on zero-based positions i,j satisfying i+j<l and n+i≤j+r. The greatest possible size is expressed by ExactSize. On this slice every nonzero entry in the first row is in the sole remaining column, so neither zero corner can be enlarged.", AssessedProvenance.FromRepo(Fischer, Gangl)),
            Node("ast-exact", "Exact triangle boundaries", "ast_exact_boundary",
                BoundaryExact(true), "ASTLeft and ASTRight require all entries in the first l and last r columns to vanish. After cropping those columns, n columns remain. Their sums are at most one and their total is n, hence each has sum one. In particular both end columns of the retained window prevent either margin from increasing.", AssessedProvenance.FromRepo(Fischer, Gangl)),
            Node("equivalence", "Gangl's maximal-boundary bijection", "exactBoundaryEquiv",
                Boundary(Seq(Call("ASTBoundary", V("n"), V("l"), V("r")), Sp, Equiv, Sp,
                    Call("ASMBoundary", V("n"), V("l"), V("r")))),
                "ASTBoundary and ASMBoundary are subtypes with the respective source conditions and both ExactSize predicates. The forward map toASM crops the left and right zero columns and rotates the resulting square by 180 degrees. Its inverse toAST rotates back and pads with zero columns. The triangular support complement corresponds to the two matrix zero corners. The two membership proofs and inverse identities therefore give an equivalence.", AssessedProvenance.FromLiterature(Gangl), DescribeRole.Definition),
            Node("rotation", "Inversion under the half-turn", "inversion_rotate",
                GridLaw("A", Eqn(Call("inversion", Call("rotate", V("A"))), Call("inversion", V("A")))),
                "For an n by w integer array, inversion sums the products A(i,j) A(k,h) over i<k and h≤j. This is the weak column inequality of Ayyer–Behrend–Fischer Section 5.4. Reversal of both index orders and exchange of the two summand positions gives a permutation of the contributing ordered pairs. Commutativity of integer multiplication preserves each term.", AssessedProvenance.FromRepo(ABF)),
            Node("crop", "Inversion under deletion of zero columns", "inversion_crop",
                CropLaw("inversion"), "An order embedding of retained columns preserves the weak column inequality. Each product involving a deleted zero column vanishes. The sum over retained pairs therefore equals the full rectangular sum.", AssessedProvenance.FromRepo(ABF)),
            Node("triangle-inversion", "Inversion on actual triangle cells", "triangleInversion_eq",
                All("n", Nat(), All("T", TriangleGrid(), Imp(Call("TriangularSupport", V("T")),
                    Eqn(Call("triangleInversion", V("T")), Call("inversion", V("T")))))),
                "The triangular statistic sums only over the defined cells of the source triangle. Zero extension leaves the sum unchanged. The analogous identity for triangleMinusOnes follows because every extra rectangular entry is zero.", AssessedProvenance.FromRepo(ABF)),
            Node("minus-one", "Minus-one preservation by Gangl's map", "minusOnes_toASM",
                Transfer("minusOnes"), "The rectangular minus-one count is the sum of the indicators of entries equal to minus one. The deleted columns contain only zeros and the half-turn permutes entries. This is Gangl Lemma 2.1's weight-preservation claim.", AssessedProvenance.FromLiterature(Gangl)),
            Node("inversion", "Inversion preservation by Gangl's map", "inversion_toASM",
                Transfer("inversion"), "The composition of zero-column deletion and a half-turn preserves the ABF inversion sum. The theorem works already for rectangular zero-extended arrays with the specified zero margins. For an AST, triangleInversion_eq identifies this with the published statistic.", AssessedProvenance.FromRepo(Gangl, ABF)),
            Node("fiber-equivalence", "Equivalence of exact joint fibers", "maximalBoundaryFiberEquiv",
                FiberLaw(Seq(Fiber(true), Sp, Equiv, Sp, Fiber(false))),
                "ASTFiber(n,l,r,m,k) consists of ASTBoundary elements whose triangleMinusOnes is m and triangleInversion is k. ASMFiber uses minusOnes and inversion on ASMBoundary. Both weights are integers. Restricting Gangl's equivalence using both preservation identities gives mutually inverse maps on these fibers, including empty fibers.", AssessedProvenance.FromRepo(Fischer, Gangl, ABF), DescribeRole.Definition),
            Node("counts", "Equality of all joint fibers on the maximal boundary", "maximalBoundary_counts",
                FiberLaw(Eqn(Call("NatCard", Fiber(true)), Call("NatCard", Fiber(false)))),
                "For every n≥1, natural l,r with l+r=n−1, and integers m,k, the two finite cardinalities agree for the exact four statistics (l,r,m,k). Each carrier is finite because signed arrays inject entrywise into finite products of a three-element type. The equality follows from the induced equivalence. This resolves the maximal-boundary restriction of the conjecture recorded in Fischer Section 8. Smaller boundary sums and the separate statistic rho are outside this assertion.", AssessedProvenance.FromRepo(Fischer, Gangl, ABF), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("behrend-fischer-2018-maximal-boundary-four-statistic-asm-ast"), ResolutionKind.Proved))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, Formula formula,
        string prose, AssessedProvenance provenance, DescribeRole role = DescribeRole.Theorem,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("maximal-asm-boundary-" + id),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance,
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula V(string name) => F.Id(name);
    private static Formula Nat() => new Formula.NamedConstant(FormulaIdentifier.Create("Nat"));
    private static Formula Integers() => Seq(Mathbb, Grp(V("Z")));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Eqn(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Leq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Add(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Sub(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Mul(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Paren(Formula body) => Seq(Open, body, Close);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(Paren(left), FormulaLogicOperator.And, Paren(right));
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(Paren(left), FormulaLogicOperator.Implies, Paren(right));
    private static Formula IffLaw(Formula left, Formula right) =>
        new Formula.Logic(Paren(left), FormulaLogicOperator.Iff, Paren(right));
    private static Formula Fin(Formula n) => Call("Fin", n);
    private static Formula Width() => Call("width", V("n"));
    private static Formula TriangleGrid() => Call("Grid", V("n"), Width());
    private static Formula Square() => Call("Grid", V("n"), V("n"));
    private static Formula Lambda(string name, Formula domain, Formula body) =>
        Seq(LambdaLower, Sp, V(name), Colon, Sp, domain, Dot, Sp, Paren(body));
    private static Formula Boundary(Formula body) => All("n", Nat(), All("l", Nat(), All("r", Nat(),
        Imp(Leq(D(1), V("n")), Imp(Eqn(Add(V("l"), V("r")), Sub(V("n"), D(1))), body)))));
    private static Formula GridLaw(string name, Formula body) => All("n", Nat(), All("w", Nat(),
        All(name, Call("Grid", V("n"), V("w")), body)));
    private static Formula TriangleIndex() => All("n", Nat(), All("i", Fin(V("n")), All("j", Fin(Width()),
        IffLaw(Call("InTriangle", V("i"), V("j")),
            And(Leq(Add(Call("val", V("i")), D(1)), Add(Call("val", V("j")), D(1))),
                Leq(Add(Call("val", V("j")), D(1)), Sub(Mul(D(2), V("n")), Add(Call("val", V("i")), D(1)))))))));
    private static Formula AstSource() => All("n", Nat(), All("T", TriangleGrid(),
        IffLaw(Call("IsAST", V("T")), And(Call("AlternatingRows", V("T")),
            And(Call("TriangularSupport", V("T")), All("j", Fin(Width()),
                Call("TopOne", Lambda("i", Fin(V("n")), Call("T", V("i"), V("j"))))))))));
    private static Formula AsmSource()
    {
        var row = Call("A", V("i"));
        var col = Lambda("i", Fin(V("n")), Call("A", V("i"), V("j")));
        return All("n", Nat(), All("A", Square(), IffLaw(Call("IsASM", V("A")),
            And(All("i", Fin(V("n")), All("j", Fin(V("n")), Call("Signed", Call("A", V("i"), V("j"))))),
                And(All("i", Fin(V("n")), And(Call("Alternates", row), Call("OneEndpoints", row))),
                    All("j", Fin(V("n")), And(Call("Alternates", col), Call("OneEndpoints", col))))))));
    }
    private static Formula BoundaryExact(bool triangle)
    {
        var name = triangle ? "T" : "A";
        var side = triangle ? "AST" : "ASM";
        return Boundary(All(name, triangle ? TriangleGrid() : Square(),
            Imp(Call("Is" + side, V(name)), Imp(Call(side + "Left", V(name), V("l")),
                Imp(Call(side + "Right", V(name), V("r")),
                    And(Call("ExactSize", Call(side + "Left", V(name)), V("l")),
                        Call("ExactSize", Call(side + "Right", V(name)), V("r"))))))));
    }
    private static Formula CropLaw(string weight) => All("n", Nat(), All("w", Nat(), All("W", Nat(),
        All("e", Call("OrderEmbedding", Fin(V("w")), Fin(V("W"))),
            All("A", Call("Grid", V("n"), V("W")),
                Imp(All("i", Fin(V("n")), All("j", Fin(V("W")),
                    Imp(Seq(Neg, Sp, Paren(Seq(V("j"), Sp, InMacro, Sp, Call("range", V("e"))))), Eqn(Call("A", V("i"), V("j")), D(0))))),
                    Eqn(Call(weight, Call("crop", V("e"), V("A"))), Call(weight, V("A")))))))));
    private static Formula Transfer(string weight) => Boundary(All("T", TriangleGrid(),
        Imp(Call("ASTLeft", V("T"), V("l")), Imp(Call("ASTRight", V("T"), V("r")),
            Eqn(Call(weight, Call("toASM", V("l"), V("r"), V("T"))), Call(weight, V("T")))))));
    private static Formula Fiber(bool triangle) => Call(triangle ? "ASTFiber" : "ASMFiber",
        V("n"), V("l"), V("r"), V("m"), V("k"));
    private static Formula FiberLaw(Formula body) => Boundary(All("m", Integers(), All("k", Integers(), body)));
}
