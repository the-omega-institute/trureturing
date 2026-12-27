using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.GaloisSubspaces;

internal sealed class StableChainsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/GaloisSubspaces/StableChains.";

    private static readonly LibraryNoteRef Webb =
        LibraryNoteRef.Create("D5/L/FiniteGroups/webb2016pgroups");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The subspaces stable under a finite Galois group form a chain exactly when the group is "
            + "cyclic and its order is a power of the characteristic exponent.",
        H("When Do the Stable Subspaces Form a Chain?"),
        Blocks(
            Paragraph(
                Text("A Galois group acts on the vector space "),
                M(F.Id("L")),
                Text(" over "),
                M(F.Id("K")),
                Text(", and one may ask which subspaces it preserves. In the simplest possible "
                    + "situation these subspaces are nested, one inside the other. This section "
                    + "determines when that happens, first for cyclic groups and then for all finite "
                    + "groups.")),
            Paragraph(
                Text("Here "),
                M(OpenBracket, F.Id("L"), Sp, Colon, Sp, F.Id("K"), CloseBracket),
                Text(" is the dimension of "),
                M(F.Id("L")),
                Text(" over "),
                M(F.Id("K")),
                Text(", and "),
                M(Op("Sub"), Underscore, Grp(F.Id("K")), Open, F.Id("L"), Close),
                Text(" is the set of "),
                M(F.Id("K")),
                Text("-linear subspaces of "),
                M(F.Id("L")),
                Text(". A set of subspaces is a chain when any two of its members are comparable by "
                    + "inclusion. The characteristic exponent "),
                M(Op("expchar"), Open, F.Id("K"), Close),
                Text(" is "),
                M(D(1)),
                Text(" in characteristic zero and equals the characteristic otherwise.")),
            Theorem("galois-subspaces-stablechains-invariant-iff-exists-ker-pow",
                "invariant_iff_exists_ker_pow", "Invariant subspaces in prime power degree",
                Rows(
                    Row(0,
                        Forall, Sp, F.Id("K"), Say("field"), Comma, Sp, SemiSpace, Forall, Sp, F.Id("L"), Slash,
                        F.Id("K"), Say("finite", "Galois"), Comma, Sp, SemiSpace, Forall, Sp, SigmaLower, Sp,
                        InMacro, Sp, Op("Gal"), Open, F.Id("L"), Slash, F.Id("K"), Close, Comma, Sp, SemiSpace,
                        Forall, Sp, F.Id("p"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace,
                        Forall, Sp, F.Id("a"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma),
                    Row(1,
                        Langle, Sp, SigmaLower, Sp, Rangle, Sp, Eq, Sp, Op("Gal"), Open, F.Id("L"), Slash,
                        F.Id("K"), Close, Sp, Land, Sp, F.Id("p"), Sp, Eq, Sp, Op("expchar"), Open, F.Id("K"),
                        Close, Sp, Land, Sp, OpenBracket, F.Id("L"), Sp, Colon, Sp, F.Id("K"), CloseBracket, Sp,
                        Eq, Sp, F.Id("p"), Caret, Grp(F.Id("a")), Sp, Rightarrow),
                    Row(2,
                        Forall, Sp, F.Id("V"), Sp, InMacro, Sp, Op("Sub"), Underscore, Grp(F.Id("K")), Open,
                        F.Id("L"), Close, Comma, Sp, SemiSpace, Open, SigmaLower, Open, F.Id("V"), Close, Sp,
                        Subseteq, Sp, F.Id("V"), Sp, Leftrightarrow, Sp, Exists, Sp, F.Id("k"), Sp, InMacro, Sp,
                        Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace, F.Id("k"), Sp, Leq, Sp, OpenBracket,
                        F.Id("L"), Sp, Colon, Sp, F.Id("K"), CloseBracket, Sp, Land, Sp, F.Id("V"), Sp, Eq, Sp,
                        Ker, Open, SigmaLower, Sp, Minus, Sp, D(1), Close, Caret, Grp(F.Id("k")), Close)),
                AssessedProvenance.FromRepo(Webb),
                Paragraph(
                    Text("Write "),
                    M(F.Id("n"), Sp, Eq, Sp, F.Id("p"), Caret, Grp(F.Id("a"))),
                    Text(" for the degree. In characteristic "),
                    M(F.Id("p")),
                    Text(" one has "),
                    M(
                        F.Id("X"), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(1), Sp, Eq, Sp, Open, F.Id("X"), Sp,
                        Minus, Sp, D(1), Close, Caret, Grp(F.Id("n"))),
                    Text(", whose monic divisors are the powers "),
                    M(Open, F.Id("X"), Sp, Minus, Sp, D(1), Close, Caret, Grp(F.Id("k"))),
                    Text(" with "),
                    M(D(0), Sp, Leq, Sp, F.Id("k"), Sp, Leq, Sp, F.Id("n")),
                    Text(". So "),
                    Ref("D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.cyclic_invariant_subspaces"),
                    Text(" leaves only the kernels of the powers of "),
                    M(SigmaLower, Sp, Minus, Sp, D(1)),
                    Text(". They form a chain with one member of each dimension, by "),
                    Ref("D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.ker_sub_one_pow"),
                    Text(". In characteristic zero the hypothesis on the degree means "),
                    M(F.Id("L"), Sp, Eq, Sp, F.Id("K")),
                    Text(".")),
                Paragraph(
                    Text("For the group algebra of a cyclic group of order "),
                    M(F.Id("p"), Caret, Grp(F.Id("a"))),
                    Text(" over a field of characteristic "),
                    M(F.Id("p")),
                    Text(" it is a standard fact that the submodules form a single chain. By the "
                        + "normal basis theorem "),
                    M(F.Id("L")),
                    Text(" is a copy of the group algebra of its Galois group."))),
            Theorem("galois-subspaces-stablechains-galois-stable-ischain-iff",
                "galois_stable_isChain_iff", "Finite Galois groups with nested stable subspaces",
                Rows(
                    Row(0,
                        Forall, Sp, F.Id("K"), Say("field"), Comma, Sp, SemiSpace, Forall, Sp, F.Id("L"), Slash,
                        F.Id("K"), Say("finite", "Galois"), Comma, Sp, SemiSpace, Forall, Sp, F.Id("p"), Sp,
                        InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace, F.Id("p"), Sp, Eq, Sp,
                        Op("expchar"), Open, F.Id("K"), Close, Sp, Rightarrow),
                    Row(1,
                        Open, OpenBrace, Sp, F.Id("V"), Sp, InMacro, Sp, Op("Sub"), Underscore, Grp(F.Id("K")),
                        Open, F.Id("L"), Close, Sp, Mid, Sp, Forall, Sp, F.Id("g"), Sp, InMacro, Sp, Op("Gal"),
                        Open, F.Id("L"), Slash, F.Id("K"), Close, Comma, Sp, SemiSpace, F.Id("g"), Open,
                        F.Id("V"), Close, Sp, Subseteq, Sp, F.Id("V"), Sp, CloseBrace, Say("is", "a", "chain")),
                    Row(2,
                        Leftrightarrow, Sp, Op("Gal"), Open, F.Id("L"), Slash, F.Id("K"), Close,
                        Say("is", "cyclic"), Sp, Land, Sp, SemiSpace, Exists, Sp, F.Id("a"), Sp, InMacro, Sp,
                        Mathbb, Grp(F.Id("N")), Comma, Sp, SemiSpace, Lvert, Sp, Op("Gal"), Open, F.Id("L"),
                        Slash, F.Id("K"), Close, Sp, Rvert, Sp, Eq, Sp, F.Id("p"), Caret, Grp(F.Id("a")),
                            Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("In characteristic zero the condition says that the Galois group is trivial. "
                        + "For finite fields it says that the degree is a power of the characteristic. "
                        + "Stable subspaces need not be fields. If "),
                    M(F.Id("p")),
                    Text(" is a prime, then in a chain of "),
                    M(F.Id("p"), Caret, Grp(F.Id("a")), Sp, Plus, Sp, D(1)),
                    Text(" subspaces only "),
                    M(F.Id("a"), Sp, Plus, Sp, D(1)),
                    Text(" are intermediate fields, by "),
                    Ref("D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.ker_sub_one_pow_isField_iff"),
                    Text(".")),
                Paragraph(
                    Text("One direction is the previous theorem. For the other let "),
                    M(F.Id("G")),
                    Text(" be the group and let "),
                    M(F.Id("b"), Underscore, Grp(F.Id("t"))),
                    Text(", for "),
                    M(F.Id("t"), Sp, InMacro, Sp, F.Id("G")),
                    Text(", be a normal basis, so that "),
                    M(
                        F.Id("g"), Open, F.Id("b"), Underscore, Grp(F.Id("t")), Close, Sp, Eq, Sp, F.Id("b"),
                        Underscore, Grp(F.Id("g"), F.Id("t"))),
                    Text(". For a subgroup "),
                    M(F.Id("H")),
                    Text(" let "),
                    M(F.Id("V"), Underscore, Grp(F.Id("H"))),
                    Text(" be the set of elements whose coordinates are constant on every coset "),
                    M(F.Id("g"), F.Id("H")),
                    Text(". It is stable, and "),
                    M(
                        F.Id("V"), Underscore, Grp(F.Id("H")), Sp, Subseteq, Sp, F.Id("V"), Underscore,
                        Grp(F.Id("U"))),
                    Text(" holds exactly when "),
                    M(F.Id("U"), Sp, Subseteq, Sp, F.Id("H")),
                    Text(". If the stable subspaces form a chain, then so do the subgroups of "),
                    M(F.Id("G")),
                    Text(", and a finite group whose subgroups form a chain is cyclic. Now "),
                    Ref("D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions.cyclic_invariant_subspaces"),
                    Text(" applies. Two different monic irreducible factors of "),
                    M(F.Id("X"), Caret, Grp(Lvert, Sp, F.Id("G"), Sp, Rvert, Sp), Sp, Minus, Sp, D(1)),
                    Text(" would give two incomparable subspaces, so "),
                    M(F.Id("X"), Sp, Minus, Sp, D(1)),
                    Text(" is the only such factor. Its multiplicity is the largest power of "),
                    M(F.Id("p")),
                    Text(" that divides "),
                    M(Lvert, Sp, F.Id("G"), Sp, Rvert),
                    Text(", so "),
                    M(Lvert, Sp, F.Id("G"), Sp, Rvert),
                    Text(" is a power of "),
                    M(F.Id("p")),
                    Text(".")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/LinearAlgebra/GaloisSubspaces/CyclicExtensions")),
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
