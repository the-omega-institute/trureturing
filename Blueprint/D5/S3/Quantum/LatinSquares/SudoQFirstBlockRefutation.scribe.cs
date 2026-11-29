using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.LatinSquares;

internal sealed class SudoQFirstBlockRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/HilbertOperators/cundenetal2026sudoq");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A conjugate pair of quantum Sudoku grids has equal ordered first-block probabilities and a nonreal four-projector trace at every block side at least three.",
        H("Higher-order quantum Sudoku first-block injectivity"),
        Blocks(
            Node("Coordinate", "Paired coordinates",
                "A block coordinate and an offset lie in ZMod N. The index (a,b) corresponds to the source's one-based index Na+b+1, using the standard residue representatives."),
            Node("Cell", "Labelled cells", "The first pair is the row and the second pair is the column."),
            Node("Grid", "Projector arrays",
                "Every cell is a complex matrix on the paired coordinate basis of dimension N squared."),
            Node("projector", "Outer product",
                "The outer product of a vector with its adjoint is the matrix with entries v_i times the conjugate of v_j."),
            Paragraph(Text("IsSudoku, CommonUnitary, firstBlockProbabilities, cycleTrace and Collision require [NeZero N]. For N = 0, ZMod 0 is the infinite type of integers. The hypothesis N ≥ 3 in the claim supplies [NeZero N].")),
            Node("IsSudoku", "Rank-one projections and the three identity sums",
                "Every cell is an outer product of a vector with conjugate dot square one. This is the normalized rank-one orthogonal projection of Definition 2.1. The row sum varies the column pair, the column sum varies the row pair, and the block sum varies the two offsets at fixed block coordinates.",
                literature: true),
            Node("CommonUnitary", "One unitary at fixed labels",
                "Definition 2.2 requires a single unitary U satisfying Q_u = U P_u U adjoint at each fixed cell label.",
                literature: true),
            Node("firstBlockProbabilities", "Ordered first-block readout",
                "The probability for outcome (s,t) at cell u is the real part of the trace of P at ((0,s),(0,t)) times P_u. The trace is real on projections of unit vectors, so this is Eq. (7.1) with the outcome index Ns+t+1.",
                literature: true),
            Node("basisMatrix", "One shifted basis",
                "In block column one the matrix is the identity plus (i−1)/N times the all-ones matrix. Elsewhere it is the identity."),
            Node("wave", "Tensor vector",
                "The first tensor factor is the basis vector with label s. The second factor is column t of the matrix chosen for block column c."),
            Node("phaseGrid", "Phase grid",
                "The cell at row (a,b), column (c,d) is the projector of the wave with first label b+c and second column label a+d. Proposition 17 and Eq. (11) of Paczos et al. give the tensor arrangement. For these matrices, the shifted all-ones term acts as phase i on the constant vector and as identity on its orthogonal complement."),
            Node("conjugateGrid", "Conjugate grid",
                "Entrywise complex conjugation uses the paired coordinate basis. It sends each cell projector to the projector of its conjugate vector and preserves the identity sums."),
            Node("cycleCells", "Ordered obstruction cells",
                "Use (0,0;0,0), (0,−1;1,0), (0,0;0,1), (0,−1;1,1) in that order. The first tensor factor is the same in all four cells."),
            Node("cycleTrace", "Four-projector trace",
                "The trace takes the product of the four projectors in the displayed order."),
            Node("Collision", "Certificate at a fixed block side",
                "Both arrays satisfy the Sudoku predicate. Every cell is a self-adjoint idempotent of matrix rank one and trace one, the ordered first-block probability functions are equal, and all labelled pair traces agree as complex numbers. The first array's four-projector trace has imaginary part 2(N−2)/N cubed, the second array's trace is its complex conjugate, and the arrays are common-unitary inequivalent."),
            Node("claim", "Direct first-block injectivity at some higher side",
                "There exists a natural number N at least three such that, for every pair P,Q of labelled grids at that side satisfying the Sudoku predicate, equality of their ordered first-block probability functions implies common-unitary equivalence."),
            Node("counterexample", "A certified collision at every higher side",
                "At every natural side N at least three, the returned pair is exactly (phaseGrid, conjugateGrid) and satisfies Collision. The normalized outer products have trace one. Each identity sum follows by reindexing the two free coordinates and using unitarity of the chosen basis matrices. The pair traces are the squares of the moduli of their vector overlaps. The four cyclic overlaps are alpha, conjugate beta, alpha, conjugate beta, with alpha=(N−1+i)/N and beta=(−1+i)/N. Their product has imaginary part 2(N−2)/N cubed, which is positive for N at least three. Cyclicity of trace and U adjoint times U equal to identity make this incompatible with common-unitary equivalence."),
            Node("result", "First-block injectivity fails at every higher side",
                "At any proposed side N at least three, the certified pair agrees on every ordered first-block probability and fails common-unitary equivalence. This settles the direct injectivity implication of Theorem 7.2(1) singled out from Section 9 Question (1).",
                role: DescribeRole.Theorem,
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cunden-facchi-la-scala-ligabo-zyczkowski-2026-first-block-injectivity"),
                    ResolutionKind.Refuted))
        ), []));

    private static DocumentBlock Node(string name, string title, string prose, bool literature = false,
        DescribeRole role = DescribeRole.Definition, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(
            DescribeId.Create("sudoq-first-block-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name),
            H(title),
            name switch
            {
                "claim" => StatementSource.FromAuthor(Disp(ClaimFormula())),
                "result" => StatementSource.FromAuthor(Disp(new Formula.Not(
                    Parenthesized(Named("claim"))))),
                _ => StatementSource.WithoutFormula(),
            },
            literature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))),
            role,
            resolution);

    private static Formula ClaimFormula()
    {
        Formula grid = Call("Grid", F.Id("N"));
        Formula assumptions = Seq(Call("IsSudoku", F.Id("P")), Sp, Land, Sp,
            Call("IsSudoku", F.Id("Q")), Sp, Land, Sp,
            new Formula.Relation(Call("firstBlockProbabilities", F.Id("P")),
                FormulaRelationOperator.Equal, Call("firstBlockProbabilities", F.Id("Q"))));
        Formula injective = Seq(Forall, Sp, F.Id("P"), Comma, F.Id("Q"), Colon, grid,
            Comma, Sp, new Formula.TypeArrow(Parenthesized(assumptions),
                Call("CommonUnitary", F.Id("P"), F.Id("Q"))));
        Formula side = Seq(Exists, Sp, F.Id("N"), Colon, Mathbb, Grp(F.Id("N")), Comma, Sp,
            F.Id("N"), Sp, Geq, Sp, D(3), Sp, Land, Sp, Parenthesized(injective));
        return new Formula.Logic(Parenthesized(Named("claim")), FormulaLogicOperator.Iff,
            Parenthesized(side));
    }

    private static Formula Named(string name) =>
        new Formula.NamedConstant(FormulaIdentifier.Create(name));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Named(name), [.. arguments]);

    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
}
