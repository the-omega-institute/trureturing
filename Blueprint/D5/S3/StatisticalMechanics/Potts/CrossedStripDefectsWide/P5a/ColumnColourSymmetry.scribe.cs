using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a;

internal sealed class ColumnColourSymmetryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Colour symmetry of strip transitions", H("Colour symmetry of strip transitions"), Blocks(
            Describe.Lean(
                DescribeId.Create("check-representatives"),
                DeclarationHandle.Create("D5/S3/StatisticalMechanics/Potts/CrossedStripDefectsWide/P5a/ColumnColourSymmetry.check_representatives"),
                H("Checking successors on colour orbit representatives"),
                StatementSource.FromAuthor(Disp(OrbitCheck())),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/SpinModels/hardin2013a229641")),
                Blocks(Paragraph(Text(
                    "Let L(p) be the list of labels of the successors of column p at a fixed defect count, " +
                    "and let C give the proposed successor list for each label. Assume the labelling is invariant under colour renaming. " +
                    "Here r ranges over the 41 representatives, p over all columns, and the relation is list permutation. " +
                    "Permuting the colour labels of both columns preserves the number of monochromatic bonds. "
                    + "The same permutation carries the successors of a column bijectively to the successors of its representative. "
                    + "It also preserves each successor's class, so the projected lists agree up to permutation and retain every multiplicity."))),
                DescribeRole.Theorem))));

    private static Formula OrbitCheck()
    {
        Formula Claim(string variable) => Seq(
            new Formula.Apply(FormulaDsl.Id("L"), [FormulaDsl.Id(variable)]), Sp, Sim, Sp,
            new Formula.Apply(FormulaDsl.Id("C"), [new Formula.Apply(FormulaDsl.Id("label"), [FormulaDsl.Id(variable)])]));
        Formula Accept(string variable, string domain) =>
            Seq(Forall, Sp, FormulaDsl.Id(variable), Sp, InMacro, Sp, FormulaDsl.Id(domain), Comma, Sp, Claim(variable));
        return new Formula.Logic(
            Seq(Open, Accept("r", "Representatives"), Close),
            FormulaLogicOperator.Implies,
            Seq(Open, Accept("p", "Columns"), Close));
    }
}
