using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Sufficiency;

internal sealed class FullBlockOccupancyDescentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ConceptDynamics/Sufficiency/FullBlockOccupancyDescent.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Classify linear updates that descend through the test of equality to a nonzero block.",
        H("Full Block Occupancy Descent"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("block-occupancy-at-target"),
                DeclarationHandle.Create(Prefix + "targetOccupancy"),
                H("Occupancy at the target block"),
                StatementSource.FromAuthor(OccupancyFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The bit for a block is set exactly when the block equals the chosen target a."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("linear-descent-at-nonzero-block"),
                DeclarationHandle.Create(Prefix + "descends_iff_avoids_target_or_invertible_copy"),
                H("Rows that avoid the target and invertible copies fixing the target"),
                StatementSource.FromAuthor(DescentFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a finite index set I, a binary block space V of width m at least "
                            + "two, and a nonzero target a in V. The update T is any linear "
                            + "endomorphism of the product. The summary space B consists of "
                            + "all Boolean patterns on I. For the all-ones target, the summary U "
                            + "tests full occupancy in each block.")),
                    Paragraph(Text(
                        "Suppose a row reaches a. If an input block in that state differs from "
                            + "a, any difference of two vectors distinct from a varies that input "
                            + "within the same occupancy fiber. Every vector is such a difference "
                            + "at width at least two, so the restriction to that block is zero. "
                            + "A nonzero restriction must then be injective, since a nonzero "
                            + "kernel vector would give a reaching state with a non-full input.")),
                    Paragraph(Text(
                        "Two invertible restrictions admit canceling nonzero changes, again "
                            + "producing a reaching state with a non-full active input. "
                            + "Finiteness determines the whole row from its block restrictions. "
                            + "The one remaining copy fixes a. Conversely, an avoiding row "
                            + "gives a constant zero bit and an invertible copy fixing a gives "
                            + "the corresponding input bit.")),
                    Paragraph(Text(
                        "At width one with a equal to one, the Boolean readout is bijective. "
                            + "On two blocks, (s, t) mapping to (s + t, 0) reaches the target in "
                            + "a row that depends on both inputs.")),
                    Paragraph(Text(
                        "At target zero, the zero update descends, reaches the target, and has "
                            + "no invertible row on a nonempty index set. On an infinite index "
                            + "set, an ultrafilter limit in the finite block space gives a "
                            + "linear row whose target test depends only on the set of full blocks. "
                            + "With a nonprincipal ultrafilter the row kills each single-block "
                            + "input and preserves constant inputs (written examples)."))),
                DescribeRole.Theorem))));

    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Equal(Formula left, Formula right) => Seq(left, Sp, Eq, Sp, right);

    private static Formula Compose(Formula left, Formula right) => Seq(left, Sp, Circ, Sp, right);

    private static Formula OccupancyFormula()
    {
        Formula readout = new Formula.Subscript(F.Id("U"), F.Id("a"));
        Formula value = Apply(readout, F.Id("x"));
        return Disp(Seq(
            Equal(new Formula.Subscript(Seq(Open, value, Close), F.Id("j")), D(1)),
            Sp, Leftrightarrow, Sp,
            Equal(new Formula.Subscript(F.Id("x"), F.Id("j")), F.Id("a"))));
    }

    private static Formula DescentFormula()
    {
        Formula blocks = F.Id("I");
        Formula summaries = F.Id("B");
        Formula a = F.Id("a");
        Formula readout = new Formula.Subscript(F.Id("U"), a);
        Formula update = F.Id("T");
        Formula coarse = F.Id("g");
        Formula x = F.Id("x");
        Formula j = F.Id("j");
        Formula i = F.Id("i");
        Formula copy = F.Id("L");
        Formula row = new Formula.Subscript(Seq(Open, Apply(update, x), Close), j);
        Formula source = new Formula.Subscript(x, i);
        Formula automorphisms = Apply(Seq(Operatorname, Grp(F.Id("GL"))), F.Id("V"));

        return Disp(new Formula.Aligned([
            Seq(Open, Exists, Sp, coarse, Colon, Sp, new Formula.TypeArrow(summaries, summaries),
                Comma, Sp, Equal(Compose(readout, update), Compose(coarse, readout)), Close),
            Seq(Leftrightarrow, Sp, Forall, Sp, j, Sp, InMacro, Sp, blocks, Comma, Sp,
                Open, Forall, Sp, x, Comma, Sp, row, Sp, Neq, Sp, a, Close, Sp, Lor),
            Seq(Open, Exists, Sp, i, Sp, InMacro, Sp, blocks, Comma, Sp,
                Exists, Sp, copy, Sp, InMacro, Sp, automorphisms, Comma, Sp,
                Equal(Apply(copy, a), a), Sp, Land, Sp, Open, Forall, Sp, x,
                Comma, Sp, Equal(row, Apply(copy, source)), Close, Close),
        ]));
    }
}
