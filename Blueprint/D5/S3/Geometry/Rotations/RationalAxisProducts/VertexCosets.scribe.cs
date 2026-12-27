using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations.RationalAxisProducts;

internal sealed class VertexCosetsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Rotations/RationalAxisProducts/VertexCosets.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Up to products of axis rotations, a rational rotation is the same thing as a choice of one lattice "
        + "class for each prime of the form 4n + 3, almost all of them standard.",
        H("Rational rotations modulo products of axis rotations"),
        Blocks(
            Paragraph(
                Text("A quaternion is a sum "),
                M(F.Id("a"), Plus, F.Id("bi"), Plus, F.Id("cj"), Plus, F.Id("dk")),
                Text(", where "),
                M(
                    F.Id("i"), Caret, Grp(D(2)), Eq, F.Id("j"), Caret, Grp(D(2)), Eq, F.Id("k"), Caret, Grp(D(2)), Eq,
                    Minus, D(1)),
                Text(" and "),
                M(F.Id("ij"), Eq, F.Id("k"), Eq, Minus, F.Id("ji")),
                Text(". Its norm "),
                M(
                    Op("N"), Open, F.Id("q"), Close, Eq, F.Id("a"), Caret, Grp(D(2)), Plus, F.Id("b"), Caret,
                    Grp(D(2)), Plus, F.Id("c"), Caret, Grp(D(2)), Plus, F.Id("d"), Caret, Grp(D(2))),
                Text(" is multiplicative. The set "),
                M(Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close),
                Text(" consists of the quaternions with rational coordinates and "),
                M(Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Close),
                Text(" of those with integer coordinates.")),
            Paragraph(
                Text("A nonzero rational quaternion "),
                M(F.Id("q")),
                Text(" acts on the pure quaternions "),
                M(F.Id("xi"), Plus, F.Id("yj"), Plus, F.Id("zk")),
                Text(" by "),
                M(F.Id("v"), Sp, Mapsto, Sp, F.Id("qvq"), Caret, Grp(Minus, D(1))),
                Text(". This is a rotation of space, and it does not change when "),
                M(F.Id("q")),
                Text(" is multiplied by a rational number. The class of "),
                M(F.Id("q")),
                Text(" up to rational factors is written "),
                M(OpenBracket, F.Id("q"), CloseBracket),
                Text(", and "),
                M(
                    Mathcal, Grp(F.Id("P")), Eq, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close, Caret,
                    Grp(Times), Slash, Mathbb, Grp(F.Id("Q")), Caret, Grp(Times)),
                Text(" is the group of these classes.")),
            Paragraph(
                Text("Fix a prime "),
                M(F.Id("p")),
                Text(". Two integers are close to each other in the "),
                M(F.Id("p")),
                Text("-adic sense when their difference is divisible by a high power of "),
                M(F.Id("p")),
                Text(". The field "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                Text(" is the completion of the rational numbers for this distance, and "),
                M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                Text(" is the ring of "),
                M(F.Id("p")),
                Text("-adic integers inside it. The quaternions with coordinates in "),
                M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                Text(" form the lattice "),
                M(
                    F.Id("L"), Eq, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")),
                    Close),
                Text(" in the four-dimensional space "),
                M(Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close),
                Text(".")),
            Paragraph(
                Text("For an invertible quaternion "),
                M(F.Id("g")),
                Text(" over "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                Text(" the set "),
                M(
                    F.Id("gL"), Eq, OpenBrace, F.Id("gz"), Sp, Mid, Sp, F.Id("z"), Sp, InMacro, Sp, F.Id("L"),
                    CloseBrace),
                Text(" is again a lattice. Two lattices are called homothetic when one is a multiple of the "
                    + "other by a nonzero number in "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                Text(". The homothety class of "),
                M(F.Id("gL")),
                Text(" is written "),
                M(Langle, Sp, F.Id("gL"), Sp, Rangle),
                Text(", the set of these classes is "),
                M(F.Id("V"), Underscore, Grp(F.Id("p"))),
                Text(", and "),
                M(F.Id("v"), Underscore, Grp(F.Id("p")), Eq, Langle, Sp, F.Id("L"), Sp, Rangle),
                Text(" is the standard class.")),
            Paragraph(
                Text("The group "),
                M(Mathcal, Grp(F.Id("P"))),
                Text(" acts on "),
                M(F.Id("V"), Underscore, Grp(F.Id("p"))),
                Text(" by "),
                M(
                    OpenBracket, F.Id("q"), CloseBracket, Sp, Cdot, Sp, Langle, Sp, F.Id("gL"), Sp, Rangle, Eq,
                    Langle, Sp, F.Id("qgL"), Sp, Rangle),
                Text(". Let "),
                M(Mathcal, Grp(F.Id("A"))),
                Text(" be the subgroup of "),
                M(Mathcal, Grp(F.Id("P"))),
                Text(" generated by the classes "),
                M(OpenBracket, F.Id("a"), Plus, F.Id("bi"), CloseBracket),
                Text(", "),
                M(OpenBracket, F.Id("a"), Plus, F.Id("bj"), CloseBracket),
                Text(" and "),
                M(OpenBracket, F.Id("a"), Plus, F.Id("bk"), CloseBracket),
                Text(" with rational "),
                M(F.Id("a")),
                Text(" and "),
                M(F.Id("b")),
                Text(". Its elements are the finite products of rational rotations about the coordinate "
                    + "axes. By "),
                Ref("D5/S3/Geometry/Rotations/RationalAxisProducts/LatticeVertices.mem_axisGroup_iff_forall_fix"),
                Text(" they are the classes that fix "),
                M(F.Id("v"), Underscore, Grp(F.Id("p"))),
                Text(" for every prime "),
                M(F.Id("p")),
                Text(" of the form "),
                M(D(4), F.Id("n"), Plus, D(3)),
                Text(".")),
            Paragraph(
                Text("Let "),
                M(F.Id("B")),
                Text(" be the set of primes of the form "),
                M(D(4), F.Id("n"), Plus, D(3)),
                Text(". A family of classes "),
                M(F.Id("x"), Underscore, Grp(F.Id("p")), Sp, InMacro, Sp, F.Id("V"), Underscore, Grp(F.Id("p"))),
                Text(" for "),
                M(F.Id("p"), Sp, InMacro, Sp, F.Id("B")),
                Text(" is called almost standard if "),
                M(F.Id("x"), Underscore, Grp(F.Id("p")), Eq, F.Id("v"), Underscore, Grp(F.Id("p"))),
                Text(" for all but finitely many "),
                M(F.Id("p")),
                Text(". The set of these families is written "),
                M(F.Id("W")),
                Text(".")),
            Definition("vertexMap", "The family of a coset", VertexMapFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The value does not depend on the choice of "),
                    M(F.Id("x")),
                    Text(" in the coset, because "),
                    M(Mathcal, Grp(F.Id("A"))),
                    Text(" fixes every "),
                    M(F.Id("v"), Underscore, Grp(F.Id("p"))),
                    Text(" with "),
                    M(F.Id("p"), Sp, InMacro, Sp, F.Id("B")),
                    Text(". The family is almost standard, because the norm of a primitive representative of "),
                    M(F.Id("x")),
                    Text(" has only finitely many prime factors."))),
            Theorem("vertexMap_bijective_equivariant", "Cosets are families of lattice classes", VertexMapBijectiveEquivariantFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Two rational rotations differ by a product of axis rotations on the right exactly "
                        + "when they move the standard classes at all primes in "),
                    M(F.Id("B")),
                    Text(" in the same way, and the images can be prescribed freely at finitely many primes. "
                        + "The second part says that a further rotation "),
                    M(F.Id("g")),
                    Text(" on the left acts at each prime separately.")),
                Paragraph(
                    Text("The quaternion "),
                    M(D(1), Plus, F.Id("i"), Plus, F.Id("j")),
                    Text(" has norm "),
                    M(D(3)),
                    Text(". Hence "),
                    M(
                        OpenBracket, D(1), Plus, F.Id("i"), Plus, F.Id("j"), CloseBracket, Sp, Cdot, Sp, F.Id("v"),
                        Underscore, Grp(D(3))),
                    Text(" is not "),
                    M(F.Id("v"), Underscore, Grp(D(3))),
                    Text(", and the coset of "),
                    M(OpenBracket, D(1), Plus, F.Id("i"), Plus, F.Id("j"), CloseBracket),
                    Text(" differs from "),
                    M(Mathcal, Grp(F.Id("A"))),
                    Text(". It agrees with "),
                    M(Mathcal, Grp(F.Id("A"))),
                    Text(" at every other prime in "),
                    M(F.Id("B")),
                    Text(".")),
                Paragraph(
                    Text("Injectivity is the description of "),
                    M(Mathcal, Grp(F.Id("A"))),
                    Text(" as a common stabiliser. For surjectivity each "),
                    M(F.Id("x"), Underscore, Grp(F.Id("p"))),
                    Text(" is represented by an integer quaternion. Right factors whose norm is a prime "
                        + "other than "),
                    M(F.Id("p")),
                    Text(" are removed by "),
                    Ref("D5/S3/Geometry/Rotations/RationalAxisProducts/PrimeNormFactors.prime_dvd_normSq_iff"),
                    Text(". This does not change the class at "),
                    M(F.Id("p")),
                    Text(" and makes the quaternion harmless at the other primes. The prescribed classes are "
                        + "then reached one prime after another."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) =>
        "vertex-cosets-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula VertexMapFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("P")), Close, Open, F.Id("p"), Sp,
            InMacro, Sp, F.Id("B"), Close, Comma, SemiSpace, Phi, Open, F.Id("x"), Mathcal, Grp(F.Id("A")), Close,
            Underscore, Grp(F.Id("p")), Eq, F.Id("x"), Sp, Cdot, Sp, F.Id("v"), Underscore, Grp(F.Id("p"))));

    private static Formula VertexMapBijectiveEquivariantFormula() => Rows(
        Row(
            Open, Phi, Sp, Colon, Sp, Mathcal, Grp(F.Id("P")), Slash, Mathcal, Grp(F.Id("A")), Sp, To, Sp, F.Id("W"),
            Close, Sp, Op("is"), Sp, Op("bijective")),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("g"), Comma, Sp, F.Id("x"), Sp, InMacro, Sp, Mathcal,
            Grp(F.Id("P")), Close, Open, F.Id("p"), Sp, InMacro, Sp, F.Id("B"), Close, Comma, SemiSpace, Phi, Open,
            F.Id("gx"), Mathcal, Grp(F.Id("A")), Close, Underscore, Grp(F.Id("p")), Eq, F.Id("g"), Sp, Cdot, Sp, Phi,
            Open, F.Id("x"), Mathcal, Grp(F.Id("A")), Close, Underscore, Grp(F.Id("p")), Close));
}
