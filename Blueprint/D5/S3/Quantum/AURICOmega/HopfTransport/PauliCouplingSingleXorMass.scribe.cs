using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingSingleXorMassDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two prescribed Pauli marginals determine an attained maximum for the mass of one XOR label.",
        H("The largest mass at one XOR label"),
        Blocks(
            Describe.Lean(DescribeId.Create("pauli-sharp-single-xor-mass"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingSingleXorMass.sharp_single_xor_mass"),
                H("The sharp bound from the paired marginal masses"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/Asymptotics/levinperes2017markovmixing")),
                Blocks(
                    Paragraph(Text(
                        "Fix an XOR label t and two nonnegative four-label marginals p and r " +
                        "with the same total mass. The greatest possible mass at t among " +
                        "joint tables with those marginals is the sum over i of the smaller " +
                        "of p(i) and r(i XOR t). Some joint table attains the sum.")),
                    Paragraph(Text(
                        "Relabel the columns by XOR with t to bring the selected entries onto " +
                        "the diagonal. Each matched entry is bounded by both its row and " +
                        "column mass. Put the smaller mass on the diagonal and distribute " +
                        "the remaining mass by the product of the two residual marginals, " +
                        "divided by their common total. At every label at least one residual " +
                        "is zero, so this product adds no diagonal mass. When the residual " +
                        "total is zero, the matched diagonal alone supplies the table.")),
                    Paragraph(Text(
                        "For normalized marginals this is the classical maximal coupling " +
                        "bound after relabeling, as in Levin and Peres, Markov Chains and " +
                        "Mixing Times, second edition, Proposition 4.7, pp. 50–51. The formal statement " +
                        "also handles equal non-unit totals and the zero-mass case."))),
                DescribeRole.Theorem)),
        []));
}
