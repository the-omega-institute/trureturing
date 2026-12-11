using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.PetojevicTamura;

internal sealed class ConditionalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/PetojevicTamura/Conditional.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/petojevictamura2026collatzprimes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform prime comparison from the critical-line theorem.",
        H("Uniform prime comparison from the critical-line theorem"), Blocks(
            Describe.Lean(DescribeId.Create("petojevic-tamura-conditional-comparison"),
                DeclarationHandle.Create(Prefix + "problem144ExpandedOfRH"), H("Uniform comparison with explicit RH input"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Given rh of type RiemannHypothesis, the following holds. Fix a natural cutoff K and a positive real tolerance ε. There exists a real X at least 2 such that, for every real x at least X and every set G of positive integers, if the symmetric difference of G and the inverse image of G under T is finite and its maximum is at most K, then discrepancy G x is strictly less than ε. The empty defect has maximum zero.")),
                    Paragraph(Text("Petojević–Tamura, Theorem 12.53, gives this comparison. The explicit RH argument is used in SelbergPort.re_half to place each open-strip zero on Re ρ = 1/2. The production Result supplies this argument from the frozen riemannHypothesis theorem in D5.S3.Zeros.GRH."))), DescribeRole.Theorem))));
}
