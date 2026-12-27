using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.VisibleDimension;

internal sealed class ConstituentTypesDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ConstituentTypes.";

    private static readonly Formula
        E = F.Id("E"), G = F.Id("G"), g = F.Id("g"), I = F.Id("I"), i = F.Id("i"), j = F.Id("j"),
        n = F.Id("n"), V = F.Id("V"), v = F.Id("v"), Y = F.Id("Y"), y = F.Id("y");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The number of irreducible real summands of a permutation representation, and the multiplicities of "
        + "the complex ones, are computed from characters and types.",
        H("Counting Real Summands through Complex Constituents"),
        Blocks(
            Paragraph(Text("Let a group G act on a finite set Y. The number l(G,Y) of irreducible summands of the real "
                + "permutation representation R^Y is the largest visible dimension of a real symmetric matrix "
                + "with this symmetry when the action is transitive. Tables of representations usually list "
                + "complex representations, so it is useful to have l(G,Y) in terms of a decomposition of "
                + "C^Y.")),
            Paragraph(Text("Write C^Y as a direct sum of irreducible subrepresentations V_i, with i in an index set I. "
                + "The character of a representation V, written phi with index V, sends g to the trace of g "
                + "on V. A representation is of real type if some basis makes all its matrices real, of "
                + "complex type if its character takes a value that is not real, and of quaternionic type if "
                + "its character is real but it is not of real type.")),
            Paragraph(Text("For the quaternion group with eight elements acting on itself by multiplication, C^Y "
                + "contains four representations of dimension one, all of real type, and two copies of a "
                + "representation of dimension two, which is of quaternionic type. The formula below gives 4 "
                + "+ 2/2 = 5 real summands.")),
            Theorem("multiplicity-from-stabiliser", "ncard_character_eq_finrank",
                "Multiplicities for a transitive action",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, Y, Colon, Op("Type"), Close, OpenBracket, Fn("Finite", Y), CloseBracket,
                        OpenBracket, Fn("MulAction", G, Y), CloseBracket, Open, y, Colon, Y, Close, Open, I,
                        Colon, Op("Type"), Close, OpenBracket, Fn("DecidableEq", I), CloseBracket, Open, V,
                        Colon, I, To, Sp, Sub(Op("Sub"), G), Open, Sup(Complexes, Y), Close, Close),
                    Indent(Open, E, Colon, Op("Type"), Close, OpenBracket, Fn("AddCommGroup", E), CloseBracket,
                        OpenBracket, Fn("Module", Complexes, E), CloseBracket, Open, Rho, Colon, Fn("Rep", G,
                        E), Close, Comma),
                    Indent(Open, G, Say("acts", "transitively", "on"), Y, Close, Land, Sp, Sup(Complexes, Y),
                        Say("is", "the", "direct", "sum", "of", "the"), Sub(V, i), Sp, Land, Open, Forall, Sp,
                        i, Sp, InMacro, Sp, I, Comma, SemiSpace, Sub(V, i), Say("is", "irreducible"), Close,
                        Land, Sp, Rho, Sp, Say("is", "irreducible"), Sp, Rightarrow),
                    Indent(Lvert, OpenBrace, i, Sp, InMacro, Sp, I, Sp, Mid, Sp, Sub(Varphi, Sub(V, i)), Eq,
                        Sub(Varphi, Rho), CloseBrace, Rvert, Eq, Op("dim"), OpenBrace, v, Sp, InMacro, Sp, E,
                        Sp, Mid, Sp, Forall, Sp, g, Sp, InMacro, Sp, G, Comma, SemiSpace, g, Cdot, Sp, y, Eq, y,
                        Sp, Rightarrow, Sp, Rho, Open, g, Close, v, Eq, v, CloseBrace),
                    Indent(Land, Open, Open, Forall, Sp, g, Sp, InMacro, Sp, G, Comma, SemiSpace, g, Cdot, Sp,
                        y, Eq, y, Sp, Rightarrow, Sp, g, Eq, D(1), Close, Rightarrow, Sp, Lvert, OpenBrace, i,
                        Sp, InMacro, Sp, I, Sp, Mid, Sp, Sub(Varphi, Sub(V, i)), Eq, Sub(Varphi, Rho),
                        CloseBrace, Rvert, Eq, Fn("dim", E), Close)), AssessedProvenance.FromRepo(),
                "This is Frobenius reciprocity for the trivial representation of a point stabiliser. "
                    + "Suppose first that G is finite. The character of C^Y counts fixed points. Its inner "
                    + "product with the character of rho is a sum over the points of Y, and by transitivity "
                    + "every point contributes the same average of the character over its stabiliser. That "
                    + "average is the dimension of the space of fixed vectors.",
                "In general G acts on the finite set Y through a finite group of permutations. If the "
                    + "elements of G that fix every point act trivially on E, then rho is a representation of "
                    + "this finite group. Otherwise both sides are zero. The vectors fixed by all these "
                    + "elements form a subrepresentation different from E, so only the zero vector is fixed "
                    + "by them, and the same holds for the larger stabiliser of y.",
                "In this case no V_i has the character of rho either. Suppose that V_i had this "
                    + "character and that k fixes every point. Then E is finite-dimensional, and rho(g k) and "
                    + "rho(g) have the same trace for every g, because k acts trivially on V_i. The maps "
                    + "rho(g) span all linear maps of E by the density theorem of Jacobson, so rho(k) is the "
                    + "identity. This holds for every such k, against the assumption.",
                "In a regular action only the identity fixes a point. All vectors of E are then fixed, "
                    + "and rho occurs as often as its dimension.",
                "Transitivity is needed. When the trivial group acts on two points, the trivial "
                    + "representation occurs twice, and its space of fixed vectors has dimension one. This "
                    + "example was checked by hand and is not compiled in Lean."),
            Theorem("length-from-types", "irrLength_eq_types",
                "The number of real summands from the types",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, Y, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", Y), CloseBracket,
                        OpenBracket, Fn("MulAction", G, Y), CloseBracket, Comma),
                    Indent(Open, Exists, Sp, n, Sp, InMacro, Sp, Naturals, Comma, SemiSpace, Exists, Sp, V,
                        Colon, Fn("Fin", n), To, Sp, Sub(Op("Sub"), G), Open, Sup(Complexes, Y), Close, Comma,
                        SemiSpace, Sup(Complexes, Y), Say("is", "the", "direct", "sum", "of", "the"), Sub(V, i),
                        Sp, Land, Open, Forall, Sp, i, Sp, InMacro, Sp, Fn("Fin", n), Comma, SemiSpace, Sub(V,
                        i), Say("is", "irreducible"), Close, Close),
                    Indent(Land, Open, Forall, Open, I, Colon, Op("Type"), Close, OpenBracket, Fn("DecidableEq",
                        I), CloseBracket, Open, V, Colon, I, To, Sp, Sub(Op("Sub"), G), Open, Sup(Complexes, Y),
                        Close, Close, Comma, SemiSpace, Sup(Complexes, Y), Say("is", "the", "direct", "sum",
                        "of", "the"), Sub(V, i), Sp, Land, Open, Forall, Sp, i, Sp, InMacro, Sp, I, Comma,
                        SemiSpace, Sub(V, i), Say("is", "irreducible"), Close, Rightarrow),
                    Indent(Indent(D(2), Cdot, Sp, Ell, Open, G, Comma, Y, Close, Eq, D(2), Cdot, Sp, Lvert,
                        OpenBrace, i, Sp, InMacro, Sp, I, Sp, Mid, Sp, Fn("IsRealType", Sub(V, i)), CloseBrace,
                        Rvert)),
                    Indent(Indent(Indent(Plus, Lvert, OpenBrace, i, Sp, InMacro, Sp, I, Sp, Mid, Sp,
                        Fn("IsComplexType", Sub(V, i)), CloseBrace, Rvert, Plus, Lvert, OpenBrace, i, Sp,
                        InMacro, Sp, I, Sp, Mid, Sp, Fn("IsQuaternionicType", Sub(V, i)), CloseBrace, Rvert))),
                    Indent(Indent(Land, Open, Forall, Sp, Varphi, Colon, G, To, Sp, Complexes, Comma, SemiSpace,
                        Lvert, OpenBrace, i, Sp, InMacro, Sp, I, Sp, Mid, Sp, Sub(Varphi, Sub(V, i)), Eq,
                        Seq(Overline, Grp(Varphi)), CloseBrace, Rvert, Eq, Lvert, OpenBrace, i, Sp, InMacro, Sp,
                        I, Sp, Mid, Sp, Sub(Varphi, Sub(V, i)), Eq, Varphi, CloseBrace, Rvert, Close)),
                    Indent(Indent(Land, Open, Forall, Sp, j, Sp, InMacro, Sp, I, Comma, SemiSpace,
                        Fn("IsQuaternionicType", Sub(V, j)), Sp, Rightarrow, Sp, Lvert, OpenBrace, i, Sp,
                        InMacro, Sp, I, Sp, Mid, Sp, Sub(Varphi, Sub(V, i)), Eq, Sub(Varphi, Sub(V, j)),
                        CloseBrace, Rvert, Sp, Say("is", "even"), Close, Close))), AssessedProvenance.FromRepo(),
                "Let m be the multiplicity of an irreducible character. The theorem says that l(G,Y) is "
                    + "the sum of m over the characters of real type, plus the sum of m over the conjugate "
                    + "pairs of characters of complex type, plus the sum of m/2 over the characters of "
                    + "quaternionic type. The last two conditions make sure that conjugate characters can be "
                    + "paired and that m/2 is an integer.",
                "Each irreducible real summand contributes one summand of real type to C^Y, or two "
                    + "conjugate summands that are not of real type. How many irreducible summands have a "
                    + "given character or type does not depend on the decomposition, so the count for one "
                    + "decomposition holds for all.",
                "For finite groups the three types and their relation to irreducible real representations "
                    + "are classical. A textbook account is Section 13.2 of J.-P. Serre, Linear "
                    + "Representations of Finite Groups. The formula is an application of that theory to a "
                    + "permutation representation.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength")),
        ]));

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Complexes => Seq(Mathbb, Grp(F.Id("C")));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula Sup(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));

    private static Formula Say(params string[] words) =>
        Seq(F.Text, Grp([.. words.SelectMany(word => new[] { Sp, F.Id(word) }), Sp]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));
}
