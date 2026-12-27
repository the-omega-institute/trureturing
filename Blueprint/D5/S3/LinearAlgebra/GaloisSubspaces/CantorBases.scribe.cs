using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.GaloisSubspaces;

internal sealed class CantorBasesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/GaloisSubspaces/CantorBases.";

    private static readonly LibraryNoteRef Hyde =
        LibraryNoteRef.Create("D5/L/CharacterSums/hyde2018normal");
    private static readonly LibraryNoteRef GaoMateer =
        LibraryNoteRef.Create("D5/L/Fourier/gaomateer2010additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The linear bijections from words onto a finite field that turn the step w to w plus its "
            + "shift into the Frobenius map are given by the Cantor bases, and their number is computed.",
        H("Cantor Bases"),
        Blocks(
            Paragraph(
                Text("In the field with "),
                M(D(1, 6)),
                Text(" elements let "),
                M(Zeta),
                Text(" be a root of "),
                M(F.Id("X"), Caret, Grp(D(4)), Sp, Plus, Sp, F.Id("X"), Sp, Plus, Sp, D(1)),
                Text(". The four elements "),
                M(D(1)),
                Text(", "),
                M(Zeta, Caret, Grp(D(2)), Sp, Plus, Sp, Zeta, Sp, Plus, Sp, D(1)),
                Text(", "),
                M(Zeta, Caret, Grp(D(2))),
                Text(" and "),
                M(Zeta, Caret, Grp(D(3))),
                Text(" have a special property. If "),
                M(F.Id("z")),
                Text(" is one of the last three, then "),
                M(F.Id("z"), Caret, Grp(D(2)), Sp, Plus, Sp, F.Id("z")),
                Text(" is the element before it. So squaring adds to each basis element its "
                    + "predecessor. On coordinates this is the Gray code, which adds to each binary "
                    + "digit the next higher one. Bases of this kind were introduced by Cantor for fast "
                    + "arithmetic. This section treats them over an arbitrary finite field "),
                M(F.Id("K")),
                Text(".")),
            Paragraph(
                Text("A word of length "),
                M(F.Id("k")),
                Text(" over a ring "),
                M(F.Id("R")),
                Text(" is a function "),
                M(F.Id("w")),
                Text(" from the positions "),
                M(D(0), Sp, Leq, Sp, F.Id("i"), Sp, Lt, Sp, F.Id("k")),
                Text(" to "),
                M(F.Id("R")),
                Text(". The set of these words is "),
                M(F.Id("R"), Caret, Grp(F.Id("k"))),
                Text(". The word "),
                M(F.Id("e"), Underscore, Grp(F.Id("i"))),
                Text(" has the digit "),
                M(D(1)),
                Text(" at position "),
                M(F.Id("i")),
                Text(" and zeros elsewhere. The shift "),
                M(F.Id("S"), Underscore, Grp(F.Id("k"))),
                Text(" is "),
                Ref("D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift"),
                Text(". It moves every digit one position down and writes "),
                M(D(0)),
                Text(" at the top. The map "),
                M(
                    F.Id("N"), Underscore, Grp(F.Id("L"), Slash, F.Id("K")), Open, F.Id("z"), Close, Sp, Eq, Sp,
                    F.Id("z"), Caret, Grp(Lvert, Sp, F.Id("K"), Sp, Rvert, Sp), Sp, Minus, Sp, F.Id("z")),
                Text(" is "),
                Ref("D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.powSubSelf"),
                Text(", and an exponent on it counts iterations. The trace is written "),
                M(Op("Tr"), Underscore, Grp(F.Id("L"), Slash, F.Id("K"))),
                Text(", and "),
                M(OpenBracket, F.Id("L"), Sp, Colon, Sp, F.Id("K"), CloseBracket),
                Text(" is the dimension of "),
                M(F.Id("L")),
                Text(" over "),
                M(F.Id("K")),
                Text(".")),
            Theorem("galois-subspaces-cantorbases-cantor-basis-tfae",
                "cantor_basis_tfae", "Three descriptions of a Cantor basis",
                Rows(
                    Row(0,
                        Forall, Sp, F.Id("p"), Say("prime"), Comma, Sp, SemiSpace, Forall, Sp, F.Id("K"),
                        Say("finite", "field", "of", "characteristic"), SemiSpace, F.Id("p"), Comma, Sp,
                        SemiSpace, Forall, Sp, F.Id("L"), Slash, F.Id("K"), Say("finite"), Comma, Sp, SemiSpace,
                        Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace,
                        F.Id("n"), Sp, Eq, Sp, OpenBracket, F.Id("L"), Sp, Colon, Sp, F.Id("K"), CloseBracket,
                        Sp, Rightarrow, Sp, Forall, Sp, Varphi, Sp, Colon, Sp, F.Id("K"), Caret, Grp(F.Id("n")),
                        Sp, To, Sp, F.Id("L"), Say("linear"), Comma),
                    Row(1, Say("the", "following", "three", "statements", "are", "equivalent"), Sp, Colon),
                    Row(2,
                        Open, D(1), Close, SemiSpace, Varphi, Say("bijective"), Sp, Land, Sp, SemiSpace, Forall,
                        Sp, F.Id("w"), Sp, InMacro, Sp, F.Id("K"), Caret, Grp(F.Id("n")), Comma, Sp, SemiSpace,
                        Varphi, Open, F.Id("w"), Sp, Plus, Sp, F.Id("S"), Underscore, Grp(F.Id("n")), F.Id("w"),
                        Close, Sp, Eq, Sp, Varphi, Open, F.Id("w"), Close, Caret,
                        Grp(Lvert, Sp, F.Id("K"), Sp, Rvert, Sp)),
                    Row(2,
                        Open, D(2), Close, SemiSpace, Varphi, Open, F.Id("e"), Underscore, Grp(D(0)), Close, Sp,
                        Neq, Sp, D(0), Sp, Land, Sp, Varphi, Open, F.Id("e"), Underscore, Grp(D(0)), Close,
                        Caret, Grp(Lvert, Sp, F.Id("K"), Sp, Rvert, Sp), Sp, Eq, Sp, Varphi, Open, F.Id("e"),
                        Underscore, Grp(D(0)), Close, Sp, Land, Sp, Forall, Sp, F.Id("i"), Comma, Sp, SemiSpace,
                        D(1), Sp, Leq, Sp, F.Id("i"), Sp, Lt, Sp, F.Id("n"), Sp, Rightarrow, Sp, Varphi, Open,
                        F.Id("e"), Underscore, Grp(F.Id("i")), Close, Caret,
                        Grp(Lvert, Sp, F.Id("K"), Sp, Rvert, Sp), Sp, Minus, Sp, Varphi, Open, F.Id("e"),
                        Underscore, Grp(F.Id("i")), Close, Sp, Eq, Sp, Varphi, Open, F.Id("e"), Underscore,
                        Grp(F.Id("i"), Sp, Minus, Sp, D(1)), Close),
                    Row(2,
                        Open, D(3), Close, SemiSpace, Open, Exists, Sp, F.Id("a"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("N")), Comma, Sp, SemiSpace, F.Id("n"), Sp, Eq, Sp, F.Id("p"), Caret,
                        Grp(F.Id("a")), Close, Sp, Land, Sp, Exists, Sp, Theta, Sp, InMacro, Sp, F.Id("L"),
                        Comma, Sp, SemiSpace, Op("Tr"), Underscore, Grp(F.Id("L"), Slash, F.Id("K")), Open,
                        Theta, Close, Sp, Neq, Sp, D(0), Sp, Land, Sp, Forall, Sp, F.Id("i"), Sp, Lt, Sp,
                        F.Id("n"), Comma, Sp, SemiSpace, Varphi, Open, F.Id("e"), Underscore, Grp(F.Id("i")),
                        Close, Sp, Eq, Sp, F.Id("N"), Underscore, Grp(F.Id("L"), Slash, F.Id("K")), Caret,
                        Grp(F.Id("n"), Sp, Minus, Sp, D(1), Sp, Minus, Sp, F.Id("i")), Open, Theta, Close)),
                AssessedProvenance.FromRepo(GaoMateer),
                Paragraph(
                    Text("Statement (2) is the recursive definition of the basis. Its first two "
                        + "conditions say that "),
                    M(Varphi, Open, F.Id("e"), Underscore, Grp(D(0)), Close),
                    Text(" is a nonzero element of "),
                    M(F.Id("K")),
                    Text(". That the elements "),
                    M(Varphi, Open, F.Id("e"), Underscore, Grp(F.Id("i")), Close),
                    Text(" form a basis need not be assumed. Statement (3) gives all solutions of the "
                        + "recursion. It includes the fact that a solution exists only when the degree "
                        + "is a power of the characteristic.")),
                Paragraph(
                    Text("The equivalence of (1) and (2) is "),
                    Ref("D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.shift_intertwiner"),
                    Text(" for the map "),
                    M(F.Id("A"), Sp, Eq, Sp, F.Id("N"), Underscore, Grp(F.Id("L"), Slash, F.Id("K"))),
                    Text(". Given (1), the degree is a power of "),
                    M(F.Id("p")),
                    Text(" by "),
                    Ref("D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.exists_injective_equivariant_iff"),
                    Text(". The recursion determines all "),
                    M(Varphi, Open, F.Id("e"), Underscore, Grp(F.Id("i")), Close),
                    Text(" from "),
                    M(
                        Theta, Sp, Eq, Sp, Varphi, Open, F.Id("e"), Underscore,
                        Grp(F.Id("n"), Sp, Minus, Sp, D(1)), Close),
                    Text(", and "),
                    M(
                        Varphi, Open, F.Id("e"), Underscore, Grp(D(0)), Close, Sp, Eq, Sp, F.Id("N"),
                        Underscore, Grp(F.Id("L"), Slash, F.Id("K")), Caret,
                        Grp(F.Id("n"), Sp, Minus, Sp, D(1)), Open, Theta, Close),
                    Text(" is the trace of "),
                    M(Theta),
                    Text(" by "),
                    Ref("D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.zeros_iterate_pow_sub_self"),
                    Text(". The same formulas lead from (3) to (2).")),
                Paragraph(
                    Text("For "),
                    M(F.Id("K")),
                    Text(" with two elements the condition on "),
                    M(Varphi, Open, F.Id("e"), Underscore, Grp(D(0)), Close),
                    Text(" leaves only "),
                    M(Varphi, Open, F.Id("e"), Underscore, Grp(D(0)), Close, Sp, Eq, Sp, D(1)),
                    Text(". In this case the construction from an element of trace one is described by "
                        + "Gao and Mateer, who attribute the basis to Cantor."))),
            Theorem("galois-subspaces-cantorbases-card-linear-equivariant",
                "card_linear_equivariant", "Number of Cantor bases",
                Rows(
                    Row(0,
                        Forall, Sp, F.Id("p"), Say("prime"), Comma, Sp, SemiSpace, Forall, Sp, F.Id("K"),
                        Say("finite", "field", "of", "characteristic"), SemiSpace, F.Id("p"), Comma, Sp,
                        SemiSpace, Forall, Sp, F.Id("L"), Slash, F.Id("K"), Say("finite"), Comma, Sp, SemiSpace,
                        Forall, Sp, F.Id("n"), Comma, Sp, F.Id("q"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")),
                        Comma, Sp, SemiSpace, F.Id("n"), Sp, Eq, Sp, OpenBracket, F.Id("L"), Sp, Colon, Sp,
                        F.Id("K"), CloseBracket, Sp, Land, Sp, F.Id("q"), Sp, Eq, Sp, Lvert, Sp, F.Id("K"), Sp,
                        Rvert, Sp, Land, Sp, Open, Exists, Sp, F.Id("a"), Sp, InMacro, Sp, Mathbb,
                        Grp(F.Id("N")), Comma, Sp, SemiSpace, F.Id("n"), Sp, Eq, Sp, F.Id("p"), Caret,
                        Grp(F.Id("a")), Close, Sp, Rightarrow),
                    Row(2,
                        Lvert, Sp, OpenBrace, Sp, Varphi, Sp, Colon, Sp, F.Id("K"), Caret, Grp(F.Id("n")), Sp,
                        To, Sp, F.Id("L"), Sp, Mid, Sp, Varphi, Say("linear", "bijective"), Sp, Land, Sp,
                        SemiSpace, Forall, Sp, F.Id("w"), Sp, InMacro, Sp, F.Id("K"), Caret, Grp(F.Id("n")),
                        Comma, Sp, SemiSpace, Varphi, Open, F.Id("w"), Sp, Plus, Sp, F.Id("S"), Underscore,
                        Grp(F.Id("n")), F.Id("w"), Close, Sp, Eq, Sp, Varphi, Open, F.Id("w"), Close, Caret,
                        Grp(F.Id("q")), Sp, CloseBrace, Sp, Rvert, Sp, Eq, Sp, F.Id("q"), Caret, Grp(F.Id("n")),
                        Sp, Minus, Sp, F.Id("q"), Caret, Grp(F.Id("n"), Sp, Minus, Sp, D(1)))),
                AssessedProvenance.FromRepo(Hyde),
                Paragraph(
                    Text("By the previous theorem the bijections correspond to the elements "),
                    M(Theta),
                    Text(" of nonzero trace. The elements of trace zero are the zeros of "),
                    M(
                        F.Id("N"), Underscore, Grp(F.Id("L"), Slash, F.Id("K")), Caret,
                        Grp(F.Id("n"), Sp, Minus, Sp, D(1))),
                    Text(", and there are "),
                    M(F.Id("q"), Caret, Grp(F.Id("n"), Sp, Minus, Sp, D(1))),
                    Text(" of them by "),
                    Ref("D5/S3/LinearAlgebra/GaloisSubspaces/FrobeniusLattice.zeros_iterate_pow_sub_self"),
                    Text(". If the degree is not a power of "),
                    M(F.Id("p")),
                    Text(", then there is no such bijection, by "),
                    Ref("D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords.exists_injective_equivariant_iff"),
                    Text(".")),
                Paragraph(
                    Text("The field with "),
                    M(D(1, 6)),
                    Text(" elements has "),
                    M(D(1, 6), Sp, Minus, Sp, D(8), Sp, Eq, Sp, D(8)),
                    Text(" Cantor bases over the field with two elements. If the degree is a power of "),
                    M(F.Id("p")),
                    Text(", the number "),
                    M(
                        F.Id("q"), Caret, Grp(F.Id("n")), Sp, Minus, Sp, F.Id("q"), Caret,
                        Grp(F.Id("n"), Sp, Minus, Sp, D(1))),
                    Text(" is also the number of elements whose conjugates form a basis of "),
                    M(F.Id("L")),
                    Text(". The general formula for that number has a factor for every divisor of the "
                        + "part of the degree that is prime to "),
                    M(F.Id("p")),
                    Text(", and here "),
                    M(D(1)),
                    Text(" is the only such divisor.")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords")),
        ]));

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(body), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(int indentation, params Formula[] parts) =>
        Seq([Amp, .. Enumerable.Repeat(Quad, indentation).SelectMany(step => new[] { step, Sp }), .. parts]);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Say(params string[] words) =>
        Seq(F.Text, Grp([.. words.SelectMany(word => new[] { Sp, F.Id(word) })]), Sp);
}
