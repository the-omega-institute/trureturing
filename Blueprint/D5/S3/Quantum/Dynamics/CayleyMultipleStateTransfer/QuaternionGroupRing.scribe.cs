using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer;

internal sealed class QuaternionGroupRingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionGroupRing.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/QuantumRouting/jiangliuwang2026orientedcayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The central quotient of three quaternion groups has 27 generating oriented connections and an involution z.",
        H("The signed quaternion connection element"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quaternion-square"),
                DeclarationHandle.Create(Prefix + "quaternion_skew_square"),
                H("The signed square"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("s"), Caret, Grp(D(2)), Eq, D(5), D(4), Open, OpenBracket, F.Id("z"), CloseBracket, Minus, D(1), Close))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In ℤ[Q], s is the sum of [c] − [c⁻¹] over the 27 images c of the positive axis triples, " +
                        "[z] is the basis element for the common central negative unit, and 1 is the group-ring unit.")),
                    Paragraph(Text("The four even central sign triples form the quotient kernel. Write p for the sum of the " +
                        "three positive axes in one quaternion group and n for its negative unit. Then (1−n)p² = " +
                        "−3(1−n). The three coordinate images commute and identify their negative units with z. The " +
                        "signed sum of the positive axis triples and their negative inverse terms is (1−[z]) times " +
                        "the product of the three copies of p. Squaring and using (1−[z])² = 2(1−[z]) gives the " +
                        "displayed identity.")),
                    Paragraph(Text("The positive connection map is injective. An inverse collision forces all three axes to " +
                        "agree and would make z trivial. Coordinatewise ratios of connections with two common axes " +
                        "generate the three factor images. The first factor embeds and supplies the two noncommuting " +
                        "quaternion axes. The quotient has order 8³/4 = 128."))),
                DescribeRole.Theorem)),
        []));
}
