using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class JoinAdjacencyDimensionExactFourResultDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourResult.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");
    private static readonly Formula Budget = F.Id("s");
    private static readonly Formula Values = Call("ExcessValues", Budget);
    private static readonly Formula Value = Call("E4Value", Budget);
    private static readonly Formula CastValue = Call("ofNat", Value);
    private static readonly Formula Feasible = Seq(D(5), Sp, Leq, Sp, Budget);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact largest four-adjacency excess under a budget on the base dimension.",
        H("Exact four-adjacency excess for single-vertex joins"),
        Blocks(
            Paragraph(Text(
                "Khan, Hayat and Haidar ask in arXiv:2612.29991v1, Remark 7.4, “Determining the exact value of E₄(s) remains open.” Section 7 defines the supremum when eligible graphs exist. It ranges over finite simple graphs of positive order, including disconnected graphs, whose base four-adjacency dimension is at most s and whose join with a single universal vertex has a 4-adjacency generator.")),
            Describe.Lean(
                DescribeId.Create("join-adjacency-exact-four-value"),
                DeclarationHandle.Create(Owner + "E4Value"),
                H("The value as a function of the budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For natural s at most seven, E4Value is the truncated natural difference s − 4. For s at least eight it is one plus the floor of s divided by two."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("join-adjacency-remark-seven-four-exact-excess"),
                DeclarationHandle.Create(Owner + "E4_exact"),
                H("The exact excess and its attainment"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Budget, Sp, Colon, Sp, F.Id("Nat"), Comma, Sp,
                    Seq(Call("E4", Budget), Sp, Eq, Sp, CastValue), Sp, Land, Sp,
                    Parens(Seq(Call("Nonempty", Values), Sp, F.Iff, Sp, Feasible)), Sp, Land, Sp,
                    Parens(Seq(Feasible, Sp, Implies, Sp,
                        Parens(Seq(Call("IsGreatest", Values, CastValue), Sp, Land, Sp,
                            Call("ExactValue", Budget, Value)))))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Adjacency distance is zero at equality, one across an edge and two otherwise. A 4-adjacency generator distinguishes each distinct pair in at least four selected positions. ExcessValues s is the set of join dimension minus base dimension for the eligible graphs, computed in the extended naturals. Both dimensions are finite and the base dimension is at most the join dimension. E4 is the extended-natural supremum, and ofNat is the natural-number inclusion. ExactValue s d says that an eligible graph has join dimension equal to its base dimension plus d and that every eligible graph has join dimension at most its base dimension plus d.")),
                    Paragraph(Text(
                        "Below budget five the class is empty. The extended-natural supremum of the empty set is zero, and no graph attains a value there. At budgets five, six and seven the respective maxima are one, two and three. At every budget s at least eight the maximum is one plus the floor of s divided by two.")),
                    Paragraph(Text(
                        "The small attaining graphs have orders five, seven and nine and dimension pairs (5, 6), (6, 8) and (7, 10). Their open-neighborhood masks, with bit j for old vertex j from zero, are [12, 24, 17, 3, 6], [88, 104, 112, 51, 45, 30, 7] and [304, 208, 480, 384, 387, 133, 262, 318, 221]. The first five, six and seven vertices, respectively, form minimum generators in the base. In each join the whole vertex set is a minimum generator. A full set of exactly four distinguishers for a pair must lie in every generator, and checked tight pairs force these minima.")),
                    Paragraph(Text(
                        "For the upper bounds, label a minimum generator of size t and encode its symmetry and zero diagonal by upper-triangle bits. Each outside vertex gives a mask of its neighbors on that generator. Basis pairs and mixed pairs must have at least four distinguishers, with each basis endpoint counted in its coordinate. Two outside masks must differ in at least four coordinates. The finite checks exclude size four and bound the number of outside vertices by zero, one and three at sizes five, six and seven. Feasibility makes the full join a generator. Only the order-ten branch with a seven-element basis needs a deletion to obtain the upper bound at budget seven.")),
                    Paragraph(Text(
                        "For seven-element bases, checked vertex augmentation and permutations cover all 2,097,152 labelled codes using 1,044 representatives. The second full-range certificate covers every admissible triple and all eight assignments of the three outside edges. For a feasible join of an order-ten base encoded in this way, the union of the full distinguisher sets of size four omits a vertex. The graph relabeling identifies the actual join with the checked rows and transports deletion of that vertex back. Every tight pair keeps all four distinguishers and every other pair loses at most one. Both full-range certificates are used in the kernel proof of the unconditional budget-seven result.")),
                    Paragraph(Text(
                        "For budget s at least eight, the repair bound for base dimension t ≤ s gives excess at most max(4, 1 + floor(t/2)), hence at most 1 + floor(s/2). Take r = floor(s/2) and use H₄,ᵣ from Theorem 7.2. Its vertices are r rows of three columns, with adjacency exactly across different rows and either different columns or two zero columns. Its nonzero columns give a base generator of size 2r. The apex and each zero-column vertex force the apex and that entire row, so the feasible join requires all 3r + 1 vertices. The repair bound forces the base dimension to equal 2r. This attains the stated maximum at both budgets 2r and 2r + 1.")),
                    Paragraph(Text(
                        "At a graph’s own base dimension t the formula gives excess at most 1 + floor(t/2), so the optimal intercept at slope 3/2 is one, attained by H₄,ᵣ for every r at least four. Through order ten the excess is at most three, first attained by the nine-vertex witness. The leading coefficient of E₄(s) is one half. The separate least-order result for a violation of the additive four bound still gives twelve, with H₄,₄ realizing excess five at order twelve. The earlier five-adjacency slope bound gives an admissible intercept of four. The optimal five-adjacency intercept and exact excess function are beyond this result."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khan-hayat-haidar-2026-remark-7-4-exact-four-excess"),
                    ResolutionKind.Proved))),
        []));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Parens(Formula formula) => Seq(Open, formula, Close);
}
