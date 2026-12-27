using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.CornerSteps;

internal sealed class TransvectionGenerationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/Matrix/CornerSteps/TransvectionGeneration.";
    private static readonly LibraryNoteRef Kobayashi =
        LibraryNoteRef.Create("D5/L/Algebra/kobayashi2015leveltwo");
    private static readonly LibraryNoteRef Nica =
        LibraryNoteRef.Create("D5/L/Algebra/nica2013lineargroups");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Generation of special linear groups over the integers and their localizations by transvections, "
        + "surjectivity of reductions, and generators of the level-two subgroup.",
        H("Generation of special linear groups by transvections"),
        Blocks(
            Paragraph(
                Text("All rings are commutative. For a finite set "),
                M(F.Id("I")),
                Text(" and a ring "),
                M(F.Id("R")),
                Text(", "),
                M(Op("SL"), Underscore, Grp(F.Id("I")), Open, F.Id("R"), Close),
                Text(" is the group of matrices of determinant one with rows and columns indexed by "),
                M(F.Id("I")),
                Text(" and entries in "),
                M(F.Id("R")),
                Text(". For "),
                M(
                    F.Id("I"), Sp, Eq, Sp, OpenBrace, Sp, F.Id("i"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Sp, Mid,
                    Sp, D(1), Sp, Leq, Sp, F.Id("i"), Sp, Leq, Sp, F.Id("n"), Sp, CloseBrace),
                Text(" it is written "),
                M(Op("SL"), Underscore, Grp(F.Id("n")), Open, F.Id("R"), Close),
                Text(". The unit vectors are "),
                M(F.Id("e"), Underscore, Grp(F.Id("i"))),
                Text(", the vector "),
                M(F.Id("u")),
                Text(" has all coordinates equal to "),
                M(D(1)),
                Text(", and "),
                M(F.Id("v"), Sp, Cdot, Sp, F.Id("w")),
                Text(" is the sum of the products "),
                M(F.Id("v"), Underscore, Grp(F.Id("i")), Sp, F.Id("w"), Underscore, Grp(F.Id("i"))),
                Text(". The entry "),
                M(DeltaLower, Underscore, Grp(F.Id("i"), Sp, F.Id("j"))),
                Text(" of the identity matrix is "),
                M(D(1)),
                Text(" for "),
                M(F.Id("i"), Sp, Eq, Sp, F.Id("j")),
                Text(" and "),
                M(D(0)),
                Text(" otherwise.")),
            Paragraph(
                Text("For "),
                M(F.Id("i"), Sp, Neq, Sp, F.Id("j")),
                Text(" the transvection "),
                M(
                    F.Id("E"), Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Open, F.Id("r"), Close, Sp, Eq, Sp, D(1),
                    Sp, Plus, Sp, F.Id("r"), Sp, F.Id("e"), Underscore, Grp(F.Id("i")), Sp, F.Id("e"), Underscore,
                    Grp(F.Id("j")), Caret, Grp(F.Id("T"))),
                Text(" is the identity matrix with the additional entry "),
                M(F.Id("r")),
                Text(" in row "),
                M(F.Id("i")),
                Text(" and column "),
                M(F.Id("j")),
                Text(". Multiplication by it adds "),
                M(F.Id("r")),
                Text(" times coordinate "),
                M(F.Id("j")),
                Text(" of a vector to coordinate "),
                M(F.Id("i")),
                Text(".")),
            Paragraph(
                Text("For an integer "),
                M(F.Id("a")),
                Text(" the ring "),
                M(Mathbb, Grp(F.Id("Z")), OpenBracket, D(1), Sp, Slash, Sp, F.Id("a"), CloseBracket),
                Text(" consists of the fractions whose denominators are powers of "),
                M(F.Id("a")),
                Text(". It is "),
                M(Mathbb, Grp(F.Id("Z"))),
                Text(" for "),
                M(F.Id("a"), Sp, Eq, Sp, D(1)),
                Text(" and the zero ring for "),
                M(F.Id("a"), Sp, Eq, Sp, D(0)),
                Text(". The groups "),
                M(F.Id("B"), Underscore, Grp(F.Id("S"))),
                Text(" of matrices supported in a block "),
                M(F.Id("S")),
                Text(", the level subgroups "),
                M(Gamma, Open, F.Id("d"), Close),
                Text(" and the diagonal matrices "),
                M(F.Id("D"), Underscore, Grp(F.Id("i"), Sp, F.Id("j"))),
                Text(" with "),
                M(Minus, D(1)),
                Text(" at two positions are those of "),
                Ref("D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.blockSubgroup"),
                Text(", "),
                Ref("D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.congruenceSubgroup"),
                Text(" and "),
                Ref("D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.signPair"),
                Text(".")),
            Definition("reduction", "Reduction modulo an integer", ReductionFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Entries are replaced by their residue classes. For "),
                    M(F.Id("q"), Sp, Eq, Sp, D(0)),
                    Text(" the map is an isomorphism."))),
            Theorem("exists_smul_primitive", "Content of an integral vector", ExistsSmulPrimitiveFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("For "),
                    M(F.Id("y"), Sp, Neq, Sp, D(0)),
                    Text(" the number "),
                    M(F.Id("d")),
                    Text(" is a greatest common divisor of the entries. For "),
                    M(F.Id("y"), Sp, Eq, Sp, D(0)),
                    Text(" one takes "),
                    M(F.Id("d"), Sp, Eq, Sp, D(0)),
                    Text(" and any unit vector, which needs a nonempty index set. The statement is a standard "
                        + "property of principal ideal domains."))),
            Theorem("exists_primitive_congr", "Lifting unimodular vectors", ExistsPrimitiveCongrFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A vector whose entries generate the unit ideal modulo "),
                    M(F.Id("q")),
                    Text(" is congruent modulo "),
                    M(F.Id("q")),
                    Text(" to a vector whose entries are coprime integers, and no new nonzero entries are "
                        + "needed. The case "),
                    M(F.Id("q"), Sp, Eq, Sp, D(0)),
                    Text(" is included. The lifting is classical.")),
                Paragraph(
                    Text("One entry is changed by a multiple of "),
                    M(F.Id("q")),
                    Text(" so that it becomes coprime to the content of the others. The prime divisors of "
                        + "that content are handled one at a time. With only one entry the statement is "
                        + "false. For "),
                    M(F.Id("q"), Sp, Eq, Sp, D(5)),
                    Text(" the number "),
                    M(D(2)),
                    Text(" is invertible modulo "),
                    M(D(5)),
                    Text(", but it is not congruent to "),
                    M(D(1)),
                    Text(" or "),
                    M(Minus, D(1)),
                    Text("."))),
            Theorem("closure_transvection_eq_top", "Generation by transvections", ClosureTransvectionEqTopFormula(), AssessedProvenance.FromLiterature(Nica),
                Paragraph(
                    Text("Here "),
                    M(Op("group"), Sp, F.Id("X")),
                    Text(" is the subgroup generated by "),
                    M(F.Id("X")),
                    Text(". The statement is classical. For "),
                    M(F.Id("a"), Sp, Neq, Sp, D(0)),
                    Text(" the ring "),
                    M(Mathbb, Grp(F.Id("Z")), OpenBracket, D(1), Sp, Slash, Sp, F.Id("a"), CloseBracket),
                    Text(" is a Euclidean domain, and the cited notes recall the generation for all "
                        + "Euclidean domains. The case "),
                    M(F.Id("a"), Sp, Eq, Sp, D(1)),
                    Text(" concerns integral matrices.")),
                Paragraph(
                    Text("A unimodular vector over "),
                    M(Mathbb, Grp(F.Id("Z")), OpenBracket, D(1), Sp, Slash, Sp, F.Id("a"), CloseBracket),
                    Text(" is a unit times a coprime integral vector. Even row operations bring the integral "
                        + "vector to the vector of its parities, by "),
                    Ref("D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.exists_move_to_odd_indicator"),
                    Text(". The column then has a unit entry, and transvections move it to a unit vector. "
                        + "The passage from columns to matrices is "),
                    Ref("D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.block_inf_congruence_le"),
                    Text(" with "),
                    M(F.Id("d"), Sp, Eq, Sp, D(1)),
                    Text("."))),
            Theorem("reduction_surjective_and_ker", "Surjectivity of the reduction", ReductionSurjectiveAndKerFormula(), AssessedProvenance.FromLiterature(Nica),
                Paragraph(
                    Text("Every matrix of determinant one modulo "),
                    M(F.Id("q")),
                    Text(" is the reduction of an integral matrix of determinant one. This is a classical "
                        + "fact, and the kernel is the principal congruence subgroup of level "),
                    M(F.Id("q")),
                    Text(". The group on the right is generated by transvections, because unimodular vectors "
                        + "modulo "),
                    M(F.Id("q")),
                    Text(" lift to coprime integral vectors, and each transvection lifts."))),
            Theorem("block_inf_congruence_two_le", "Generators at level two", BlockInfCongruenceTwoLeFormula(), AssessedProvenance.FromRepo(Kobayashi),
                Paragraph(
                    Text("For "),
                    M(F.Id("S"), Sp, Eq, Sp, F.Id("I")),
                    Text(" this says that the matrices congruent to the identity modulo "),
                    M(D(2)),
                    Text(" are generated by the transvections "),
                    M(F.Id("E"), Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Open, D(2), Sp, F.Id("r"), Close),
                    Text(" and the matrices "),
                    M(F.Id("D"), Underscore, Grp(F.Id("i"), Sp, F.Id("j"))),
                    Text(". For "),
                    M(F.Id("b"), Sp, Eq, Sp, D(1)),
                    Text(" this is the known generating set of the level-two subgroup of the integral group. "
                        + "The corresponding set for integral matrices of determinant "),
                    M(D(1)),
                    Text(" or "),
                    M(Minus, D(1)),
                    Text(", with single signs in place of pairs, is recalled in the introduction of the "
                        + "cited paper.")),
                Paragraph(
                    Text("For even "),
                    M(F.Id("b")),
                    Text(" the number "),
                    M(D(2)),
                    Text(" is invertible, the congruence is void, and the statement is the generation of "),
                    M(F.Id("B"), Underscore, Grp(F.Id("S"))),
                    Text(" by its transvections. For odd "),
                    M(F.Id("b")),
                    Text(" a unimodular column is again a unit times a coprime integral column, and every "
                        + "element of "),
                    M(Mathbb, Grp(F.Id("Z")), OpenBracket, D(1), Sp, Slash, Sp, F.Id("b"), CloseBracket),
                    Text(" is an integer plus a multiple of "),
                    M(D(4)),
                    Text(". The unit is therefore congruent to "),
                    M(D(1)),
                    Text(" or "),
                    M(Minus, D(1)),
                    Text(" modulo "),
                    M(D(4)),
                    Text(", and three even transvections replace it by that sign."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) => "corner-steps-transvection-generation-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula ReductionFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("q"), Sp, InMacro, Sp,
            Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Pi, Underscore, Grp(F.Id("q")), Sp, Colon, Sp, Op("SL"),
            Underscore, Grp(F.Id("I")), Open, Mathbb, Grp(F.Id("Z")), Close, Sp, To, Sp, Op("SL"), Underscore,
            Grp(F.Id("I")), Open, Mathbb, Grp(F.Id("Z")), Sp, Slash, Sp, F.Id("q"), Close, Comma, Sp, Quad, Sp,
            Forall, Sp, F.Id("g"), Sp, InMacro, Sp, Op("SL"), Underscore, Grp(F.Id("I")), Open, Mathbb,
            Grp(F.Id("Z")), Close, Comma, Sp, Quad, Sp, Forall, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp, InMacro, Sp,
            F.Id("I"), Comma, Sp, Quad, Sp, Pi, Underscore, Grp(F.Id("q")), Open, F.Id("g"), Close, Underscore,
            Grp(F.Id("i"), Sp, F.Id("j")), Sp, Eq, Sp, F.Id("g"), Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Sp, Plus,
            Sp, F.Id("q"), Sp, Mathbb, Grp(F.Id("Z")));

    private static Formula ExistsSmulPrimitiveFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, F.Id("I"), Sp, Neq, Sp, Varnothing, Sp,
            Implies, Sp, Forall, Sp, F.Id("y"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("I")), Comma,
            Sp, Quad, Sp, Exists, Sp, F.Id("d"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Comma, Sp, Quad, Sp, Exists,
            Sp, F.Id("x"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("I")), Comma, Sp, Quad, Sp,
            F.Id("y"), Sp, Eq, Sp, F.Id("d"), Sp, F.Id("x"), Sp, Land, Sp, Exists, Sp, F.Id("w"), Sp, InMacro, Sp,
            Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("I")), Comma, Sp, Quad, Sp, F.Id("w"), Sp, Cdot, Sp, F.Id("x"),
            Sp, Eq, Sp, D(1));

    private static Formula ExistsPrimitiveCongrFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("S"), Sp, Subseteq, Sp,
            F.Id("I"), Comma, Sp, Quad, Sp, D(2), Sp, Leq, Sp, Lvert, Sp, F.Id("S"), Sp, Rvert, Sp, Implies, Sp,
            Forall, Sp, F.Id("q"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("y"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("I")), Comma, Sp, Quad, Sp, Open,
            Forall, Sp, F.Id("j"), Sp, InMacro, Sp, F.Id("I"), Sp, Setminus, Sp, F.Id("S"), Comma, Sp, Quad, Sp,
            F.Id("y"), Underscore, Grp(F.Id("j")), Sp, Eq, Sp, D(0), Close, Sp, Land, Sp, Open, Exists, Sp, F.Id("w"),
            Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("I")), Comma, Sp, Quad, Sp, Exists, Sp,
            F.Id("t"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Comma, Sp, Quad, Sp, F.Id("w"), Sp, Cdot, Sp,
            F.Id("y"), Sp, Plus, Sp, F.Id("t"), Sp, F.Id("q"), Sp, Eq, Sp, D(1), Close, Sp, Implies, Sp, Exists, Sp,
            F.Id("x"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("I")), Comma, Sp, Quad, Sp, Open,
            Forall, Sp, F.Id("j"), Sp, InMacro, Sp, F.Id("I"), Sp, Setminus, Sp, F.Id("S"), Comma, Sp, Quad, Sp,
            F.Id("x"), Underscore, Grp(F.Id("j")), Sp, Eq, Sp, D(0), Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("i"),
            Sp, InMacro, Sp, F.Id("I"), Comma, Sp, Quad, Sp, F.Id("q"), Sp, Mid, Sp, F.Id("x"), Underscore,
            Grp(F.Id("i")), Sp, Minus, Sp, F.Id("y"), Underscore, Grp(F.Id("i")), Close, Sp, Land, Sp, Exists, Sp,
            F.Id("w"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("I")), Comma, Sp, Quad, Sp, F.Id("w"),
            Sp, Cdot, Sp, F.Id("x"), Sp, Eq, Sp, D(1));

    private static Formula ClosureTransvectionEqTopFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("a"), Sp, InMacro, Sp,
            Mathbb, Grp(F.Id("Z")), Comma, Sp, Quad, Sp, Op("group"), Sp, OpenBrace, Sp, F.Id("E"), Underscore,
            Grp(F.Id("i"), Sp, F.Id("j")), Open, F.Id("r"), Close, Sp, Mid, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp,
            InMacro, Sp, F.Id("I"), Comma, Sp, F.Id("i"), Sp, Neq, Sp, F.Id("j"), Comma, Sp, F.Id("r"), Sp, InMacro,
            Sp, Mathbb, Grp(F.Id("Z")), OpenBracket, D(1), Sp, Slash, Sp, F.Id("a"), CloseBracket, Sp, CloseBrace, Sp,
            Eq, Sp, Op("SL"), Underscore, Grp(F.Id("I")), Open, Mathbb, Grp(F.Id("Z")), OpenBracket, D(1), Sp, Slash,
            Sp, F.Id("a"), CloseBracket, Close);

    private static Formula ReductionSurjectiveAndKerFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("q"), Sp, InMacro, Sp,
            Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Pi, Underscore, Grp(F.Id("q")), Open, Op("SL"), Underscore,
            Grp(F.Id("I")), Open, Mathbb, Grp(F.Id("Z")), Close, Close, Sp, Eq, Sp, Op("SL"), Underscore,
            Grp(F.Id("I")), Open, Mathbb, Grp(F.Id("Z")), Sp, Slash, Sp, F.Id("q"), Close, Sp, Land, Sp, Ker, Sp, Pi,
            Underscore, Grp(F.Id("q")), Sp, Eq, Sp, Gamma, Open, F.Id("q"), Close);

    private static Formula BlockInfCongruenceTwoLeFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("b"), Sp, InMacro, Sp,
            Mathbb, Grp(F.Id("Z")), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("S"), Sp, Subseteq, Sp, F.Id("I"), Comma,
            Sp, Quad, Sp, Forall, Sp, F.Id("H"), Sp, Leq, Sp, Op("SL"), Underscore, Grp(F.Id("I")), Open, Mathbb,
            Grp(F.Id("Z")), OpenBracket, D(1), Sp, Slash, Sp, F.Id("b"), CloseBracket, Close, Comma, Sp, Quad, Sp,
            Open, Forall, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp, InMacro, Sp, F.Id("S"), Comma, Sp, Quad, Sp,
            F.Id("i"), Sp, Neq, Sp, F.Id("j"), Sp, Implies, Sp, F.Id("D"), Underscore, Grp(F.Id("i"), Sp, F.Id("j")),
            Sp, InMacro, Sp, F.Id("H"), Sp, Land, Sp, Forall, Sp, F.Id("r"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")),
            OpenBracket, D(1), Sp, Slash, Sp, F.Id("b"), CloseBracket, Comma, Sp, Quad, Sp, F.Id("E"), Underscore,
            Grp(F.Id("i"), Sp, F.Id("j")), Open, D(2), Sp, F.Id("r"), Close, Sp, InMacro, Sp, F.Id("H"), Close, Sp,
            Implies, Sp, Forall, Sp, F.Id("g"), Sp, InMacro, Sp, F.Id("B"), Underscore, Grp(F.Id("S")), Comma, Sp,
            Quad, Sp, F.Id("g"), Sp, InMacro, Sp, Gamma, Open, D(2), Close, Sp, Implies, Sp, F.Id("g"), Sp, InMacro,
            Sp, F.Id("H"));
}
