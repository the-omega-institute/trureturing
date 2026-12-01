using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Cartesian;

internal sealed class SquareFreeCodeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Words/Cartesian/SquareFreeCode";
    private const string Problem = "shibata-mieno-koppl-inenaga-2026-cartesian-tree-square-free";
    private const string BitRecurrence = "D5/S1/Words/Complexity/ThueMorseReducedAbelianOdd";
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Bool = F.Id("Bool");
    private static readonly Formula Shape = F.Id("Shape");
    private static readonly Formula Word = Function(Nat, Bool);
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Automata/shibatamienokopplinenaga2026squarefreeness");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An infinite binary word avoids Cartesian-tree squares of half-length at least four.",
        H("Binary Cartesian-tree square avoidance"),
        Blocks(
            Paragraph(Text("For alphabet size two and threshold four, Table 1 of Shibata, Mieno, "
                + "Köppl and Inenaga, Relaxation of Square-Freeness (arXiv:2607.00674v2), has a question "
                + "mark and Table 2 marks infinity as conjectural. The pre-probe candidate was the "
                + "paper's fixed point from a under a → abc, b → ac, c → b, encoded by "
                + "a → 0000, b → 0101, c → 1111. It begins 000001011111. At zero-based "
                + "start 2 and half-length 4 its halves are "
                + "0001 and 0111, both with the same four-node right path. The width-five encoding "
                + "below is a later construction. The dossier's bounded prior-art search found no "
                + "earlier all-position result for this specific cell.")),
            Definition("shape-type", "Shape", "Ordered tree shapes",
                Signature(Shape, F.Id("Type")),
                "A shape is an ordered binary tree without node labels. Equality compares the left "
                + "and right subtrees in order and is decidable."),
            Definition("empty-shape", "empty", "The empty shape",
                Signature(F.Id("empty"), Shape),
                "The empty constructor has no root."),
            Definition("fork-shape", "fork", "A root with two ordered subtrees",
                Signature(F.Id("fork"), Function(Shape, Function(Shape, Shape))),
                "The first argument is the left subtree and the second is the right subtree."),
            Definition("list-shape", "shape", "The Cartesian-tree shape of a binary list",
                Signature(F.Id("shape"), Function(Call("List", Bool), Shape)),
                "Use false before true and choose the leftmost minimum at every root. If there is a "
                + "zero, the first zero is the root. Its left subtree is a right path on the leading "
                + "ones and its right subtree is computed on the suffix after that zero. An all-one "
                + "list gives a right path of its length, including the empty shape at length zero."),
            Definition("window-shape", "window", "The Cartesian-tree shape of a factor",
                Signature(F.Id("window"), Function(Word, Function(Nat, Function(Nat, Shape)))),
                "For a one-sided binary word w, start i and length h, take the bits at positions "
                + "i through i+h−1 in order and apply shape. The interval is half-open and can be empty."),
            Describe.Lean(DescribeId.Create("shibata-binary-witness"),
                DeclarationHandle.Create(Module + ".shibata_binary_witness"),
                H("An infinite binary word for every half-length at least four"),
                StatementSource.FromAuthor(Disp(Witness())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Encode a square-free ternary source by sending 0, 1 and 2 to "
                        + "00011, 00101 and 01100 in source order. The scan used in the proof computes "
                        + "the same shape as the leftmost-minimum recursion. Deleting the first or "
                        + "last bit removes the corresponding extreme inorder node and splices in "
                        + "its remaining child, if present. Iterating both deletions shows that "
                        + "equal trees agree on every pair of corresponding inorder subintervals.")),
                    Paragraph(Text("At half-lengths 4, 5 and 6 the two halves fit inside four "
                        + "codewords at every phase. The finite check compares their trees at all "
                        + "five phases of all 18 square-free length-four ternary contexts, giving "
                        + "90 comparisons per half-length. For h at least 7, equality on the "
                        + "length-seven prefixes forces equal phases. This follows from the 12 "
                        + "ternary triples with unequal neighbors at each of the five phases. "
                        + "Equal phases imply h=5k with k positive. At a common phase the length-five tree "
                        + "determines the first of its two source letters at phases 0 through 3 "
                        + "and the second at phase 4. The check ranges over all nine ordered pairs "
                        + "at each phase. The k corresponding windows along each half then give "
                        + "equal adjacent source blocks of length k, a contradiction.")),
                    Paragraph(Text("Take the source letter at n to be one plus m(n+1) minus m(n), "
                        + "where m(n) is the parity of the binary digit sum of n. Its even "
                        + "positions copy the bit at half the index and its odd positions complement "
                        + "the bit at the floor of half the index. An odd overlap "
                        + "period forces alternation and contradicts equality at the period shift. "
                        + "An even overlap period descends to half the period on a single parity "
                        + "class. A square of half-length p in the source makes m(i+p+j)−m(i+j) "
                        + "constant for 0≤j≤p. The endpoint bits force twice that constant into "
                        + "the interval from −1 to 1, so the constant vanishes and gives the "
                        + "excluded overlap."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(Problem), ResolutionKind.Proved))),
        [DocumentEdge.Dependency.Create(GidRef.Create(BitRecurrence))]));

    private static DocumentBlock Definition(string id, string declaration, string title,
        Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula Signature(Formula name, Formula type) => Seq(name, Sp, Colon, Sp, type);

    private static Formula Function(Formula domain, Formula range) =>
        Seq(Open, domain, Sp, To, Sp, range, Close);

    private static Formula Witness()
    {
        Formula word = F.Id("w"), start = F.Id("i"), half = F.Id("h");
        var guard = new Formula.Relation(D(4), FormulaRelationOperator.LessThanOrEqual, half);
        var distinct = NotEqual(Call("window", word, start, half),
            Call("window", word, Add(start, half), half));
        return Bind(FormulaQuantifier.Exists, "w", Word,
            Bind(FormulaQuantifier.ForAll, "i", Nat,
                Bind(FormulaQuantifier.ForAll, "h", Nat,
                    new Formula.Logic(guard, FormulaLogicOperator.Implies, distinct))));
    }

    private static Formula Bind(FormulaQuantifier quantifier, string variable, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(variable), type, body);
}
