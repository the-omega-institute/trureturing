using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.CornerSteps;

internal sealed class EvenColumnReductionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transvections, level subgroups and the reduction of an integral column by even row operations.",
        H("Transvections, level subgroups and even row operations"),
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
                Text("The Euclidean algorithm turns an integral column with coprime entries into a unit "
                    + "vector by adding multiples of one entry to another. If only even multiples may be "
                    + "added, the parity of every entry is fixed. The results below show that nothing else is "
                    + "preserved, and they reduce questions about generators of a group of matrices to "
                    + "questions about moving single columns.")),
            Definition("shear", "Rank-one unimodular matrices", ShearFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The determinant is "),
                    M(D(1), Sp, Plus, Sp, F.Id("w"), Sp, Cdot, Sp, F.Id("v"), Sp, Eq, Sp, D(1)),
                    Text(". The transvection "),
                    M(F.Id("E"), Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Open, F.Id("r"), Close),
                    Text(" is "),
                    M(
                        F.Id("S"), Open, F.Id("r"), Sp, F.Id("e"), Underscore, Grp(F.Id("i")), Comma, Sp, F.Id("e"),
                        Underscore, Grp(F.Id("j")), Close),
                    Text("."))),
            Definition("blockSubgroup", "Matrices supported in a block", BlockSubgroupFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Outside the rows and columns of "),
                    M(F.Id("S")),
                    Text(" such a matrix agrees with the identity. The group "),
                    M(F.Id("B"), Underscore, Grp(F.Id("S"))),
                    Text(" is a copy of the special linear group of the set "),
                    M(F.Id("S")),
                    Text("."))),
            Definition("congruenceSubgroup", "Level subgroups", CongruenceSubgroupFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This is the group of matrices congruent to the identity modulo "),
                    M(F.Id("d")),
                    Text(". It is a normal subgroup, because it is the kernel of the reduction modulo "),
                    M(F.Id("d")),
                    Text("."))),
            Definition("signPair", "Pairs of signs", SignPairFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The matrix is diagonal, with "),
                    M(Minus, D(1)),
                    Text(" at the positions "),
                    M(F.Id("i")),
                    Text(" and "),
                    M(F.Id("j")),
                    Text(". It has determinant one and is congruent to the identity modulo "),
                    M(D(2)),
                    Text("."))),
            Definition("shearRows", "Admissible functionals", ShearRowsFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("For fixed "),
                    M(F.Id("v")),
                    Text(" the matrices "),
                    M(F.Id("S"), Open, F.Id("v"), Comma, Sp, F.Id("w"), Close),
                    Text(" multiply by adding the vectors "),
                    M(F.Id("w")),
                    Text(". The set is therefore an additive group."))),
            Definition("shearColumns", "Admissible vectors", ShearColumnsFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This is the same construction with the roles of the two vectors exchanged. It is "
                        + "an additive group as well."))),
            Theorem("shear_mulVec", "The action on vectors", ShearMulVecFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The matrix moves every vector along "),
                    M(F.Id("v")),
                    Text(", by an amount given by the functional "),
                    M(F.Id("w")),
                    Text(". The formula follows by expanding "),
                    M(
                        Open, D(1), Sp, Plus, Sp, F.Id("v"), Sp, F.Id("w"), Caret, Grp(F.Id("T")), Close, Sp,
                        F.Id("x")),
                    Text("."))),
            Theorem("exists_dual_mulVec", "Unimodular vectors stay unimodular", ExistsDualMulVecFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("If "),
                    M(F.Id("w"), Sp, Cdot, Sp, F.Id("y"), Sp, Eq, Sp, D(1)),
                    Text(", then the vector "),
                    M(F.Id("w"), Caret, Grp(F.Id("T")), Sp, F.Id("g"), Caret, Grp(Minus, D(1))),
                    Text(" pairs to "),
                    M(D(1)),
                    Text(" with "),
                    M(F.Id("g"), Sp, F.Id("y")),
                    Text(". Over the integers the condition says that the entries of "),
                    M(F.Id("y")),
                    Text(" have no common divisor except "),
                    M(D(1)),
                    Text(" and "),
                    M(Minus, D(1)),
                    Text("."))),
            Theorem("generator_mem_block", "Generators inside a block", GeneratorMemBlockFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Both kinds of matrices change only rows and columns of "),
                    M(F.Id("S")),
                    Text(", and they differ from the identity by multiples of "),
                    M(F.Id("d")),
                    Text(" and of "),
                    M(D(2)),
                    Text(" respectively."))),
            Theorem("block_inf_congruence_le", "Reduction to single columns", BlockInfCongruenceLeFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The first hypothesis provides the transvections of the block that are congruent to "
                        + "the identity modulo "),
                    M(F.Id("d")),
                    Text(". The second one says that inside every smaller block "),
                    M(F.Id("P")),
                    Text(" a unimodular column congruent to "),
                    M(F.Id("e"), Underscore, Grp(F.Id("c"))),
                    Text(" can be moved to "),
                    M(F.Id("e"), Underscore, Grp(F.Id("c"))),
                    Text(" by elements of "),
                    M(F.Id("H")),
                    Text(" of the same kind. The conclusion is that "),
                    M(F.Id("H")),
                    Text(" contains the complete level subgroup of the block.")),
                Paragraph(
                    Text("The proof is an induction on the size of "),
                    M(F.Id("S")),
                    Text(". An element of "),
                    M(F.Id("H")),
                    Text(" moves the column "),
                    M(F.Id("c")),
                    Text(" of a given matrix to "),
                    M(F.Id("e"), Underscore, Grp(F.Id("c"))),
                    Text(". Transvections then clear the row "),
                    M(F.Id("c")),
                    Text(", and the matrix that remains lies in the block of the smaller set."))),
            Theorem("exists_move_to_odd_indicator", "Even operations reduce a column to its parities", ExistsMoveToOddIndicatorFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(F.Id("y"), Underscore, Grp(F.Id("i")), Sp, Op("mod"), Sp, D(2)),
                    Text(" is "),
                    M(D(0)),
                    Text(" or "),
                    M(D(1)),
                    Text(". For example the column "),
                    M(Open, D(5), Comma, Sp, D(8), Close),
                    Text(" is moved to "),
                    M(Open, D(1), Comma, Sp, D(0), Close),
                    Text(", and "),
                    M(Open, D(3), Comma, Sp, D(5), Close),
                    Text(" is moved to "),
                    M(Open, D(1), Comma, Sp, D(1), Close),
                    Text(". Since even operations preserve parities, this is the simplest form that can be "
                        + "expected.")),
                Paragraph(
                    Text("Division with an even quotient makes the absolute value of an entry at most equal "
                        + "to that of the divisor. Repeating this, one reaches a column whose nonzero entries "
                        + "all have the same absolute value. Coprimality makes that value "),
                    M(D(1)),
                    Text(", and the signs are corrected with the matrices "),
                    M(F.Id("D"), Underscore, Grp(F.Id("i"), Sp, F.Id("j"))),
                    Text(" and with even transvections. A set "),
                    M(F.Id("S")),
                    Text(" with one element has to be excluded, because then "),
                    M(F.Id("B"), Underscore, Grp(F.Id("S"))),
                    Text(" is trivial and the entry "),
                    M(Minus, D(1)),
                    Text(" cannot be changed to "),
                    M(D(1)),
                    Text("."))))));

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

    private static string Slug(string name) => "corner-steps-even-column-reduction-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula ShearFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("R"), Sp, Op("ring"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("v"), Comma, Sp, F.Id("w"), Sp, InMacro, Sp, F.Id("R"), Caret,
            Grp(F.Id("I")), Comma, Sp, Quad, Sp, F.Id("w"), Sp, Cdot, Sp, F.Id("v"), Sp, Eq, Sp, D(0), Sp, Implies,
            Sp, F.Id("S"), Open, F.Id("v"), Comma, Sp, F.Id("w"), Close, Sp, Eq, Sp, D(1), Sp, Plus, Sp, F.Id("v"),
            Sp, F.Id("w"), Caret, Grp(F.Id("T")), Sp, InMacro, Sp, Op("SL"), Underscore, Grp(F.Id("I")), Open,
            F.Id("R"), Close);

    private static Formula BlockSubgroupFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("R"), Sp, Op("ring"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("S"), Sp, Subseteq, Sp, F.Id("I"), Comma, Sp, Quad, Sp, F.Id("B"),
            Underscore, Grp(F.Id("S")), Sp, Eq, Sp, OpenBrace, Sp, F.Id("g"), Sp, InMacro, Sp, Op("SL"), Underscore,
            Grp(F.Id("I")), Open, F.Id("R"), Close, Sp, Mid, Sp, Forall, Sp, F.Id("j"), Sp, InMacro, Sp, F.Id("I"),
            Sp, Setminus, Sp, F.Id("S"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("i"), Sp, InMacro, Sp, F.Id("I"),
            Comma, Sp, Quad, Sp, F.Id("g"), Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Sp, Eq, Sp, DeltaLower,
            Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Sp, Land, Sp, F.Id("g"), Underscore, Grp(F.Id("j"), Sp,
            F.Id("i")), Sp, Eq, Sp, DeltaLower, Underscore, Grp(F.Id("j"), Sp, F.Id("i")), Sp, CloseBrace);

    private static Formula CongruenceSubgroupFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("R"), Sp, Op("ring"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("d"), Sp, InMacro, Sp, F.Id("R"), Comma, Sp, Quad, Sp, Gamma, Open,
            F.Id("d"), Close, Sp, Eq, Sp, OpenBrace, Sp, F.Id("g"), Sp, InMacro, Sp, Op("SL"), Underscore,
            Grp(F.Id("I")), Open, F.Id("R"), Close, Sp, Mid, Sp, Forall, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp,
            InMacro, Sp, F.Id("I"), Comma, Sp, Quad, Sp, F.Id("d"), Sp, Mid, Sp, F.Id("g"), Underscore, Grp(F.Id("i"),
            Sp, F.Id("j")), Sp, Minus, Sp, DeltaLower, Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Sp, CloseBrace);

    private static Formula SignPairFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("R"), Sp, Op("ring"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp, InMacro, Sp, F.Id("I"), Comma, Sp,
            Quad, Sp, F.Id("i"), Sp, Neq, Sp, F.Id("j"), Sp, Implies, Sp, F.Id("D"), Underscore, Grp(F.Id("i"), Sp,
            F.Id("j")), Sp, InMacro, Sp, Op("SL"), Underscore, Grp(F.Id("I")), Open, F.Id("R"), Close, Sp, Land, Sp,
            Forall, Sp, F.Id("k"), Comma, Sp, F.Id("l"), Sp, InMacro, Sp, F.Id("I"), Comma, Sp, Quad, Sp, Open,
            F.Id("D"), Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Close, Underscore, Grp(F.Id("k"), Sp, F.Id("l")),
            Sp, Eq, Sp, Begin, Grp(F.Id("cases")), Sp, Minus, DeltaLower, Underscore, Grp(F.Id("k"), Sp, F.Id("l")),
            Sp, Amp, Sp, F.Id("k"), Sp, Eq, Sp, F.Id("i"), Sp, Lor, Sp, F.Id("k"), Sp, Eq, Sp, F.Id("j"), Sp,
            RowBreak, Sp, DeltaLower, Underscore, Grp(F.Id("k"), Sp, F.Id("l")), Sp, Amp, Sp, Op("else"), Sp, End,
            Grp(F.Id("cases")));

    private static Formula ShearRowsFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("R"), Sp, Op("ring"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("H"), Sp, Leq, Sp, Op("SL"), Underscore, Grp(F.Id("I")), Open,
            F.Id("R"), Close, Comma, Sp, Quad, Sp, Forall, Sp, F.Id("v"), Sp, InMacro, Sp, F.Id("R"), Caret,
            Grp(F.Id("I")), Comma, Sp, Quad, Sp, Op("Rows"), Underscore, Grp(F.Id("H")), Open, F.Id("v"), Close, Sp,
            Eq, Sp, OpenBrace, Sp, F.Id("w"), Sp, InMacro, Sp, F.Id("R"), Caret, Grp(F.Id("I")), Sp, Mid, Sp,
            F.Id("w"), Sp, Cdot, Sp, F.Id("v"), Sp, Eq, Sp, D(0), Sp, Land, Sp, F.Id("S"), Open, F.Id("v"), Comma, Sp,
            F.Id("w"), Close, Sp, InMacro, Sp, F.Id("H"), Sp, CloseBrace);

    private static Formula ShearColumnsFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("R"), Sp, Op("ring"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("H"), Sp, Leq, Sp, Op("SL"), Underscore, Grp(F.Id("I")), Open,
            F.Id("R"), Close, Comma, Sp, Quad, Sp, Forall, Sp, F.Id("w"), Sp, InMacro, Sp, F.Id("R"), Caret,
            Grp(F.Id("I")), Comma, Sp, Quad, Sp, Op("Columns"), Underscore, Grp(F.Id("H")), Open, F.Id("w"), Close,
            Sp, Eq, Sp, OpenBrace, Sp, F.Id("v"), Sp, InMacro, Sp, F.Id("R"), Caret, Grp(F.Id("I")), Sp, Mid, Sp,
            F.Id("w"), Sp, Cdot, Sp, F.Id("v"), Sp, Eq, Sp, D(0), Sp, Land, Sp, F.Id("S"), Open, F.Id("v"), Comma, Sp,
            F.Id("w"), Close, Sp, InMacro, Sp, F.Id("H"), Sp, CloseBrace);

    private static Formula ShearMulVecFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("R"), Sp, Op("ring"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("v"), Comma, Sp, F.Id("w"), Comma, Sp, F.Id("x"), Sp, InMacro, Sp,
            F.Id("R"), Caret, Grp(F.Id("I")), Comma, Sp, Quad, Sp, F.Id("w"), Sp, Cdot, Sp, F.Id("v"), Sp, Eq, Sp,
            D(0), Sp, Implies, Sp, F.Id("S"), Open, F.Id("v"), Comma, Sp, F.Id("w"), Close, Sp, F.Id("x"), Sp, Eq, Sp,
            F.Id("x"), Sp, Plus, Sp, Open, F.Id("w"), Sp, Cdot, Sp, F.Id("x"), Close, Sp, F.Id("v"));

    private static Formula ExistsDualMulVecFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("R"), Sp, Op("ring"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("g"), Sp, InMacro, Sp, Op("SL"), Underscore, Grp(F.Id("I")), Open,
            F.Id("R"), Close, Comma, Sp, Quad, Sp, Forall, Sp, F.Id("y"), Sp, InMacro, Sp, F.Id("R"), Caret,
            Grp(F.Id("I")), Comma, Sp, Quad, Sp, Open, Exists, Sp, F.Id("w"), Sp, InMacro, Sp, F.Id("R"), Caret,
            Grp(F.Id("I")), Comma, Sp, Quad, Sp, F.Id("w"), Sp, Cdot, Sp, F.Id("y"), Sp, Eq, Sp, D(1), Close, Sp,
            Implies, Sp, Exists, Sp, F.Id("w"), Sp, InMacro, Sp, F.Id("R"), Caret, Grp(F.Id("I")), Comma, Sp, Quad,
            Sp, F.Id("w"), Sp, Cdot, Sp, Open, F.Id("g"), Sp, F.Id("y"), Close, Sp, Eq, Sp, D(1));

    private static Formula GeneratorMemBlockFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("R"), Sp, Op("ring"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("S"), Sp, Subseteq, Sp, F.Id("I"), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("i"), Comma, Sp, F.Id("j"), Sp, InMacro, Sp, F.Id("S"), Comma, Sp, Quad, Sp, F.Id("i"), Sp, Neq, Sp,
            F.Id("j"), Sp, Implies, Sp, Open, Forall, Sp, F.Id("d"), Comma, Sp, F.Id("r"), Sp, InMacro, Sp, F.Id("R"),
            Comma, Sp, Quad, Sp, F.Id("d"), Sp, Mid, Sp, F.Id("r"), Sp, Implies, Sp, F.Id("E"), Underscore,
            Grp(F.Id("i"), Sp, F.Id("j")), Open, F.Id("r"), Close, Sp, InMacro, Sp, F.Id("B"), Underscore,
            Grp(F.Id("S")), Sp, Land, Sp, F.Id("E"), Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Open, F.Id("r"),
            Close, Sp, InMacro, Sp, Gamma, Open, F.Id("d"), Close, Close, Sp, Land, Sp, F.Id("D"), Underscore,
            Grp(F.Id("i"), Sp, F.Id("j")), Sp, InMacro, Sp, F.Id("B"), Underscore, Grp(F.Id("S")), Sp, Land, Sp,
            F.Id("D"), Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Sp, InMacro, Sp, Gamma, Open, D(2), Close);

    private static Formula BlockInfCongruenceLeFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("R"), Sp, Op("ring"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("d"), Sp, InMacro, Sp, F.Id("R"), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("H"), Sp, Leq, Sp, Op("SL"), Underscore, Grp(F.Id("I")), Open, F.Id("R"), Close, Comma, Sp, Quad, Sp,
            Forall, Sp, F.Id("S"), Sp, Subseteq, Sp, F.Id("I"), Comma, Sp, Quad, Sp, Open, Forall, Sp, F.Id("i"),
            Comma, Sp, F.Id("j"), Sp, InMacro, Sp, F.Id("S"), Comma, Sp, Quad, Sp, F.Id("i"), Sp, Neq, Sp, F.Id("j"),
            Sp, Implies, Sp, Forall, Sp, F.Id("r"), Sp, InMacro, Sp, F.Id("R"), Comma, Sp, Quad, Sp, F.Id("d"), Sp,
            Mid, Sp, F.Id("r"), Sp, Implies, Sp, F.Id("E"), Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Open,
            F.Id("r"), Close, Sp, InMacro, Sp, F.Id("H"), Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("P"), Sp,
            Subseteq, Sp, F.Id("S"), Comma, Sp, Quad, Sp, D(2), Sp, Leq, Sp, Lvert, Sp, F.Id("P"), Sp, Rvert, Sp,
            Implies, Sp, Forall, Sp, F.Id("c"), Sp, InMacro, Sp, F.Id("P"), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("y"), Sp, InMacro, Sp, F.Id("R"), Caret, Grp(F.Id("I")), Comma, Sp, Quad, Sp, Open, Forall, Sp,
            F.Id("j"), Sp, InMacro, Sp, F.Id("I"), Sp, Setminus, Sp, F.Id("P"), Comma, Sp, Quad, Sp, F.Id("y"),
            Underscore, Grp(F.Id("j")), Sp, Eq, Sp, D(0), Close, Sp, Land, Sp, Open, Exists, Sp, F.Id("w"), Sp,
            InMacro, Sp, F.Id("R"), Caret, Grp(F.Id("I")), Comma, Sp, Quad, Sp, F.Id("w"), Sp, Cdot, Sp, F.Id("y"),
            Sp, Eq, Sp, D(1), Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("i"), Sp, InMacro, Sp, F.Id("I"), Comma, Sp,
            Quad, Sp, F.Id("d"), Sp, Mid, Sp, F.Id("y"), Underscore, Grp(F.Id("i")), Sp, Minus, Sp, DeltaLower,
            Underscore, Grp(F.Id("i"), Sp, F.Id("c")), Close, Sp, Implies, Sp, Exists, Sp, F.Id("h"), Sp, InMacro, Sp,
            F.Id("H"), Comma, Sp, Quad, Sp, F.Id("h"), Sp, InMacro, Sp, F.Id("B"), Underscore, Grp(F.Id("P")), Sp,
            Land, Sp, F.Id("h"), Sp, InMacro, Sp, Gamma, Open, F.Id("d"), Close, Sp, Land, Sp, F.Id("h"), Sp,
            F.Id("y"), Sp, Eq, Sp, F.Id("e"), Underscore, Grp(F.Id("c")), Close, Sp, Implies, Sp, Forall, Sp,
            F.Id("g"), Sp, InMacro, Sp, F.Id("B"), Underscore, Grp(F.Id("S")), Comma, Sp, Quad, Sp, F.Id("g"), Sp,
            InMacro, Sp, Gamma, Open, F.Id("d"), Close, Sp, Implies, Sp, F.Id("g"), Sp, InMacro, Sp, F.Id("H"));

    private static Formula ExistsMoveToOddIndicatorFormula() => Seq(
            Forall, Sp, F.Id("I"), Sp, Op("finite"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("S"), Sp, Subseteq, Sp,
            F.Id("I"), Comma, Sp, Quad, Sp, D(2), Sp, Leq, Sp, Lvert, Sp, F.Id("S"), Sp, Rvert, Sp, Implies, Sp,
            Forall, Sp, F.Id("H"), Sp, Leq, Sp, Op("SL"), Underscore, Grp(F.Id("I")), Open, Mathbb, Grp(F.Id("Z")),
            Close, Comma, Sp, Quad, Sp, Open, Forall, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp, InMacro, Sp, F.Id("S"),
            Comma, Sp, Quad, Sp, F.Id("i"), Sp, Neq, Sp, F.Id("j"), Sp, Implies, Sp, F.Id("E"), Underscore,
            Grp(F.Id("i"), Sp, F.Id("j")), Open, D(2), Close, Sp, InMacro, Sp, F.Id("H"), Sp, Land, Sp, F.Id("D"),
            Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Sp, InMacro, Sp, F.Id("H"), Close, Sp, Implies, Sp, Forall, Sp,
            F.Id("y"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("I")), Comma, Sp, Quad, Sp, Open,
            Forall, Sp, F.Id("j"), Sp, InMacro, Sp, F.Id("I"), Sp, Setminus, Sp, F.Id("S"), Comma, Sp, Quad, Sp,
            F.Id("y"), Underscore, Grp(F.Id("j")), Sp, Eq, Sp, D(0), Close, Sp, Land, Sp, Open, Exists, Sp, F.Id("w"),
            Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Caret, Grp(F.Id("I")), Comma, Sp, Quad, Sp, F.Id("w"), Sp, Cdot,
            Sp, F.Id("y"), Sp, Eq, Sp, D(1), Close, Sp, Implies, Sp, Exists, Sp, F.Id("h"), Sp, InMacro, Sp,
            F.Id("H"), Comma, Sp, Quad, Sp, F.Id("h"), Sp, InMacro, Sp, F.Id("B"), Underscore, Grp(F.Id("S")), Sp,
            Land, Sp, F.Id("h"), Sp, InMacro, Sp, Gamma, Open, D(2), Close, Sp, Land, Sp, Forall, Sp, F.Id("i"), Sp,
            InMacro, Sp, F.Id("I"), Comma, Sp, Quad, Sp, Open, F.Id("h"), Sp, F.Id("y"), Close, Underscore,
            Grp(F.Id("i")), Sp, Eq, Sp, F.Id("y"), Underscore, Grp(F.Id("i")), Sp, Op("mod"), Sp, D(2));
}
