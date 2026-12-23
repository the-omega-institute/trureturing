using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Sufficiency;

internal sealed class BlockOccupancyDescentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ConceptDynamics/Sufficiency/BlockOccupancyDescent.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Classify linear updates that descend through existential block occupancy.",
        H("Block Occupancy Descent"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("existential-block-occupancy"),
                DeclarationHandle.Create(Prefix + "occupancy"),
                H("Existential block occupancy"),
                StatementSource.FromAuthor(OccupancyFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A block is occupied when at least one coordinate is nonzero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("linear-occupancy-descent-classification"),
                DeclarationHandle.Create(Prefix + "descends_iff_zero_or_invertible_copy"),
                H("Zero rows and invertible single-block copies"),
                StatementSource.FromAuthor(DescentFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let I be any finite index set, m a natural number at least two, and V "
                            + "the space of binary vectors of width m. The fine update T is any "
                            + "linear endomorphism of the product of these blocks, including "
                            + "singular maps. P is existential block occupancy and B is the "
                            + "space of Boolean summaries indexed by I.")),
                    Paragraph(Text(
                        "Within one output row, each restriction to one input block is zero or "
                            + "injective because all nonzero vectors in that input block have the "
                            + "same occupancy. Injectivity is equivalent to bijectivity on V.")),
                    Paragraph(Text(
                        "Two bijective restrictions allow two inputs with the same occupied "
                            + "blocks, one giving cancellation in the row and the other giving "
                            + "a nonzero value. Equality on single-block inputs determines the "
                            + "whole linear row. Conversely, a zero row or an invertible copy "
                            + "determines its output bit from the input occupancy.")),
                    Paragraph(Text(
                        "At width one, the occupancy readout is bijective. The two-block "
                            + "map sending (a, b) to (a + b, 0) descends and its first row "
                            + "depends on both input blocks.")),
                    Paragraph(Text(
                        "Finiteness lets the single-block restrictions determine the whole row. "
                            + "For an infinite index set, a nonprincipal ultrafilter selects the "
                            + "unique value in the finite block space whose preimage belongs to the ultrafilter. "
                            + "Repeating this linear limit in every output row gives a descended "
                            + "update because the zero test is membership of the zero-block set "
                            + "in the ultrafilter. Its rows vanish on single-block inputs and "
                            + "preserve nonzero constant inputs (written example)."))),
                DescribeRole.Theorem))));

    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Equal(Formula left, Formula right) => Seq(left, Sp, Eq, Sp, right);

    private static Formula Compose(Formula left, Formula right) => Seq(left, Sp, Circ, Sp, right);

    private static Formula OccupancyFormula()
    {
        Formula projected = Apply(F.Id("P"), F.Id("x"));
        return Disp(Seq(
            Equal(new Formula.Subscript(Seq(Open, projected, Close), F.Id("j")), D(1)),
            Sp, Leftrightarrow, Sp,
            new Formula.Subscript(F.Id("x"), F.Id("j")), Sp, Neq, Sp, D(0)));
    }

    private static Formula DescentFormula()
    {
        Formula blocks = F.Id("I");
        Formula summaries = F.Id("B");
        Formula readout = F.Id("P");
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
                Open, Forall, Sp, x, Comma, Sp, Equal(row, D(0)), Close, Sp, Lor),
            Seq(Open, Exists, Sp, i, Sp, InMacro, Sp, blocks, Comma, Sp,
                Exists, Sp, copy, Sp, InMacro, Sp, automorphisms, Comma, Sp,
                Forall, Sp, x, Comma, Sp, Equal(row, Apply(copy, source)), Close),
        ]));
    }
}
