using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.GroupWords;

internal sealed class TwistedRotationFixedWordsDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Petrides =
        LibraryNoteRef.Create("D5/L/WordFactorizations/petrides2022shiftregisters");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The number of words fixed by each power of a rotation that applies a map in every slot, and the criterion for "
        + "these numbers to be those of the plain rotation.",
        H("Fixed words of a twisted rotation"),
        Blocks(
            Describe.Lean(DescribeId.Create("twisted-rotation-fixed-words"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/GroupWords/TwistedRotationFixedWords.card_fixed_twistedRotation"),
                H("Fixed words of the powers of a twisted rotation"),
                StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(Petrides),
                Blocks([.. Prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem))));

    private static readonly string[] Prose =
    [
        "A word X has a letter of the finite set A in each of N slots, numbered modulo N. The map τ(i) from A to itself belongs to "
        + "slot i and need not be bijective. The twisted rotation T(τ) sends X to the word whose letter in slot i is τ(i) applied to X(i - 1). "
        + "The composite once around the ring is h(τ), which applies τ(0) first and τ(N - 1) last. The plain rotation is T(id), with the identity "
        + "in every slot. The exponents of T and h denote iteration, and gcd(0, N) = N. The operator TFAE says that the listed "
        + "statements are pairwise equivalent.",
        "The letter of T(τ)^m X in slot i is P(X(i - m)), where P is the composite of the m maps in the consecutive slots ending at i, with slots "
        + "repeated when m exceeds N. "
        + "Write g for gcd(m, N). The step from i to i + m splits the slots into g cycles of length N/g, and each of the slots 0, ..., g - 1 lies in "
        + "a different cycle. A word is fixed when each letter is the image of the letter one step before it on its cycle. "
        + "On one cycle this is a closed ring with a map on each edge, and the number of such labellings is the number of fixed points of the composite "
        + "around that cycle, by the count of labellings without a broken edge in PermutationRingBrokenEdges. This composite "
        + "consists of N(m/g) maps in consecutive slots.",
        "It remains to compare such composites for different end slots. If the end moves from i to i + 1, the first map and the new last map both belong to "
        + "slot i + 1. The composite changes from b after a to a after b, where a is τ(i + 1). The map a is a bijection between the fixed points of "
        + "the two composites. So their number is the number for the end slot N - 1, where the composite is the iterate of h(τ) with exponent m/g. The product "
        + "over the g cycles gives the count.",
        "For m = 1 the count is the number of fixed points of h(τ), and the plain rotation has card(A) fixed words. Equality for the first power "
        + "therefore forces h(τ) to be the identity, and then the counts agree for every power.",
        "Two special cases follow by substitution. They are not separate Lean declarations. If every map is the same involution without fixed points, "
        + "for example the complement of a block of bits, the count is card(A)^g when mN is even and 0 when mN is odd. "
        + "If exactly one slot carries this involution and the others the identity, the count is card(A)^g when m/g is even and 0 when m/g is odd. "
        + "For one-bit slots the plain rotation and the rotation that complements one bit are the pure and the complementary circulating "
        + "shift registers, whose cycles of each length are counted by Petrides.",
        "The theorem compares numbers of fixed words. It does not count the words of exact period m, which would need a further Möbius inversion."
    ];

    private static Formula X(string name) => F.Id(name);
    private static Formula Word(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Word(name), [.. args]);
    private static Formula App(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Nat => Seq(Mathbb, Grp(X("N")));
    private static Formula N => X("N");
    private static Formula M => X("m");
    private static Formula G => Call("gcd", M, N);
    private static Formula Words => new Formula.TypeArrow(Call("ZMod", N), X("A"));
    private static Formula IdWord => Word("id");
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula CountOf(string name, Formula type, Formula map) => Call("card",
        Seq(OpenBrace, Sp, X(name), Sp, Colon, Sp, type, Sp, Mid, Sp, Equal(App(map, X(name)), X(name)), Sp, CloseBrace));
    private static Formula Rotation(Formula twist) => Sub(X("T"), twist);
    private static Formula FixedWords(Formula twist) => CountOf("X", Words, Pow(Rotation(twist), M));
    private static Formula Loop => Sub(X("h"), F.Tau);

    private static Formula Statement() => All("A", Word("FiniteType"),
        Seq(Forall, Sp, N, Sp, InMacro, Sp, Nat, Comma, Sp,
            new Formula.Logic(Par(new Formula.Relation(D(1), FormulaRelationOperator.LessThanOrEqual, N)),
                FormulaLogicOperator.Implies,
                Par(Seq(Forall, Sp, F.Tau, Sp, Colon, Sp,
                    new Formula.TypeArrow(Call("ZMod", N), Par(new Formula.TypeArrow(X("A"), X("A")))), Comma, Sp,
                    new Formula.Aligned([
                        Seq(Amp, Par(All("m", Nat, Equal(FixedWords(F.Tau),
                            Pow(CountOf("a", X("A"), Pow(Loop, Seq(M, Slash, G))), G)))), Sp, Land),
                        Seq(Amp, Par(All("m", Nat, Equal(FixedWords(IdWord), Pow(Call("card", X("A")), G)))), Sp, Land),
                        Seq(Amp, Call("TFAE",
                            Par(All("m", Nat, Equal(FixedWords(F.Tau), FixedWords(IdWord)))),
                            Par(Equal(CountOf("X", Words, Rotation(F.Tau)), CountOf("X", Words, Rotation(IdWord)))),
                            Par(Equal(Loop, IdWord))))]))))));
}
