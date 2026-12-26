using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.CornerSteps;

internal sealed class CornerGroupDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/Matrix/CornerSteps/CornerGroup.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The corner steps and a congruence condition that places an integral matrix in the group they "
        + "generate.",
        H("The corner steps and the group they generate"),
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
                Text("The corner step "),
                M(F.Id("C"), Underscore, Grp(F.Id("k"))),
                Text(" is the identity matrix of size "),
                M(F.Id("n")),
                Text(" with the entries of row "),
                M(F.Id("k")),
                Text(" replaced by ones. It replaces coordinate "),
                M(F.Id("k")),
                Text(" of a vector by the sum of all coordinates. If the columns of a matrix "),
                M(F.Id("g")),
                Text(" are vectors "),
                M(F.Id("v"), Underscore, Grp(D(1))),
                Text(" to "),
                M(F.Id("v"), Underscore, Grp(F.Id("n"))),
                Text(", then the columns of "),
                M(F.Id("g"), Sp, F.Id("C"), Underscore, Grp(F.Id("k"))),
                Text(" are "),
                M(F.Id("v"), Underscore, Grp(F.Id("k"))),
                Text(" and the sums "),
                M(F.Id("v"), Underscore, Grp(F.Id("k")), Sp, Plus, Sp, F.Id("v"), Underscore, Grp(F.Id("j"))),
                Text(" with "),
                M(F.Id("j"), Sp, Neq, Sp, F.Id("k")),
                Text(". In terms of the cone spanned by the vectors "),
                M(F.Id("v"), Underscore, Grp(F.Id("j"))),
                Text(", the step cuts off the corner at "),
                M(F.Id("v"), Underscore, Grp(F.Id("k"))),
                Text(" through the sums along the edges that leave this corner.")),
            Paragraph(
                Text("The same matrix counts letters in the Arnoux-Rauzy substitution that fixes the letter "),
                M(F.Id("k")),
                Text(" and appends "),
                M(F.Id("k")),
                Text(" to every other letter. Its entry in row "),
                M(F.Id("i")),
                Text(" and column "),
                M(F.Id("j")),
                Text(" is the number of letters "),
                M(F.Id("i")),
                Text(" in the image of the letter "),
                M(F.Id("j")),
                Text(". These substitutions are defined in "),
                Ref("D5/L/Rewriting/berthe2013balance"),
                Text(".")),
            Definition("cornerStep", "The corner steps", CornerStepFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The row "),
                    M(F.Id("k")),
                    Text(" of this matrix is "),
                    M(F.Id("u"), Caret, Grp(F.Id("T"))),
                    Text(" and the other rows are those of the identity. For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(2)),
                    Text(" the two corner steps are the transvections "),
                    M(F.Id("E"), Underscore, Grp(D(1), Comma, D(2)), Open, D(1), Close),
                    Text(" and "),
                    M(F.Id("E"), Underscore, Grp(D(2), Comma, D(1)), Open, D(1), Close),
                    Text("."))),
            Definition("cornerGroup", "The group of the corner steps", CornerGroupFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Op("group"), Sp, F.Id("X")),
                    Text(" is the subgroup generated by "),
                    M(F.Id("X")),
                    Text(". Its elements are the products of corner steps and their inverses."))),
            Theorem("mem_cornerGroup_of_congr", "A congruence condition for membership", MemCornerGroupOfCongrFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Gamma, Open, D(2), Close),
                    Text(" is the group of matrices congruent to the identity modulo "),
                    M(D(2)),
                    Text(", and "),
                    M(Open, F.Id("g"), Sp, F.Id("u"), Close, Underscore, Grp(F.Id("i"))),
                    Text(" is the sum of the entries in row "),
                    M(F.Id("i")),
                    Text(" of "),
                    M(F.Id("g")),
                    Text(". Each corner step satisfies "),
                    M(
                        F.Id("C"), Underscore, Grp(F.Id("k")), Sp, F.Id("u"), Sp, Eq, Sp, F.Id("u"), Sp, Plus, Sp,
                        Open, F.Id("n"), Sp, Minus, Sp, D(1), Close, Sp, F.Id("e"), Underscore, Grp(F.Id("k"))),
                    Text(", so the row sums change in steps of "),
                    M(F.Id("n"), Sp, Minus, Sp, D(1)),
                    Text(". The theorem says that a matrix with odd diagonal, even remaining entries and row "
                        + "sums congruent to "),
                    M(D(1)),
                    Text(" modulo "),
                    M(D(2), Sp, Open, F.Id("n"), Sp, Minus, Sp, D(1), Close),
                    Text(" is a product of corner steps and their inverses.")),
                Paragraph(
                    Text("For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(3)),
                    Text(" the condition on the row sums is a congruence modulo "),
                    M(D(4)),
                    Text(". The matrix "),
                    M(F.Id("E"), Underscore, Grp(F.Id("i"), Sp, F.Id("j")), Open, D(2), Close),
                    Text(" satisfies the first condition but not the second one, and it does not lie in "),
                    M(F.Id("G"), Underscore, Grp(D(3))),
                    Text(". This follows from "),
                    Ref("D5/S3/LinearAlgebra/Matrix/CornerSteps/CornerStabilizer.mem_cornerGroup_iff"),
                    Text(", which describes all elements of "),
                    M(F.Id("G"), Underscore, Grp(F.Id("n"))),
                    Text(".")),
                Paragraph(
                    Text("The proof writes several shears "),
                    M(D(1), Sp, Plus, Sp, F.Id("v"), Sp, F.Id("w"), Caret, Grp(F.Id("T"))),
                    Text(" with "),
                    M(F.Id("w"), Sp, Cdot, Sp, F.Id("v"), Sp, Eq, Sp, D(0)),
                    Text(" as products of corner steps. The product "),
                    M(
                        F.Id("C"), Underscore, Grp(F.Id("j")), Sp, F.Id("C"), Underscore, Grp(F.Id("i")), Sp,
                        F.Id("C"), Underscore, Grp(F.Id("j")), Caret, Grp(Minus, D(1))),
                    Text(", for example, is the shear with "),
                    M(
                        F.Id("v"), Sp, Eq, Sp, F.Id("e"), Underscore, Grp(F.Id("i")), Sp, Plus, Sp, F.Id("e"),
                        Underscore, Grp(F.Id("j"))),
                    Text(" and "),
                    M(
                        F.Id("w"), Sp, Eq, Sp, F.Id("e"), Underscore, Grp(F.Id("j")), Sp, Minus, Sp, F.Id("e"),
                        Underscore, Grp(F.Id("i"))),
                    Text(". Such products move the vector "),
                    M(F.Id("g"), Sp, F.Id("u")),
                    Text(", which is congruent to "),
                    M(F.Id("u")),
                    Text(" modulo "),
                    M(D(2), Sp, Open, F.Id("n"), Sp, Minus, Sp, D(1), Close),
                    Text(", to "),
                    M(F.Id("u")),
                    Text(" itself. There remains a matrix in "),
                    M(Gamma, Open, D(2), Close),
                    Text(" that fixes "),
                    M(F.Id("u")),
                    Text(".")),
                Paragraph(
                    Text("The transpose "),
                    M(F.Id("C"), Underscore, Grp(F.Id("k")), Caret, Grp(F.Id("T"))),
                    Text(" sends "),
                    M(F.Id("e"), Underscore, Grp(F.Id("k"))),
                    Text(" to "),
                    M(F.Id("u")),
                    Text(". Conjugation by it turns the remaining matrix into one that fixes "),
                    M(F.Id("e"), Underscore, Grp(F.Id("k"))),
                    Text(". After multiplication by one further shear this matrix lies in the block of size "),
                    M(F.Id("n"), Sp, Minus, Sp, D(1)),
                    Text(" on the other coordinates. The conjugates of the level-two generators of this "
                        + "block are products of corner steps, and "),
                    Ref("D5/S3/LinearAlgebra/Matrix/CornerSteps/TransvectionGeneration.block_inf_congruence_two_le"),
                    Text(" applies."))))));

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

    private static string Slug(string name) => "corner-steps-corner-group-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula CornerStepFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, D(1), Sp, Leq, Sp, F.Id("k"), Sp,
            Leq, Sp, F.Id("n"), Sp, Implies, Sp, F.Id("C"), Underscore, Grp(F.Id("k")), Sp, Eq, Sp, D(1), Sp, Plus,
            Sp, F.Id("e"), Underscore, Grp(F.Id("k")), Sp, Open, F.Id("u"), Sp, Minus, Sp, F.Id("e"), Underscore,
            Grp(F.Id("k")), Close, Caret, Grp(F.Id("T")), Sp, InMacro, Sp, Op("SL"), Underscore, Grp(F.Id("n")), Open,
            Mathbb, Grp(F.Id("Z")), Close);

    private static Formula CornerGroupFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, F.Id("G"),
            Underscore, Grp(F.Id("n")), Sp, Eq, Sp, Op("group"), Sp, OpenBrace, Sp, F.Id("C"), Underscore,
            Grp(F.Id("k")), Sp, Mid, Sp, D(1), Sp, Leq, Sp, F.Id("k"), Sp, Leq, Sp, F.Id("n"), Sp, CloseBrace, Sp,
            Leq, Sp, Op("SL"), Underscore, Grp(F.Id("n")), Open, Mathbb, Grp(F.Id("Z")), Close);

    private static Formula MemCornerGroupOfCongrFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("g"), Sp, InMacro, Sp, Op("SL"), Underscore, Grp(F.Id("n")), Open, Mathbb, Grp(F.Id("Z")), Close,
            Comma, Sp, Quad, Sp, F.Id("g"), Sp, InMacro, Sp, Gamma, Open, D(2), Close, Sp, Land, Sp, Open, Forall, Sp,
            F.Id("i"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, D(1), Sp, Leq, Sp, F.Id("i"), Sp,
            Leq, Sp, F.Id("n"), Sp, Implies, Sp, D(2), Sp, Open, F.Id("n"), Sp, Minus, Sp, D(1), Close, Sp, Mid, Sp,
            Open, F.Id("g"), Sp, F.Id("u"), Close, Underscore, Grp(F.Id("i")), Sp, Minus, Sp, D(1), Close, Sp,
            Implies, Sp, F.Id("g"), Sp, InMacro, Sp, F.Id("G"), Underscore, Grp(F.Id("n")));
}
