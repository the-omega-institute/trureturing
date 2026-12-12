using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations;

internal sealed class CompletelyPositiveDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/CompletelyPositive";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One-copy completely positive branches for exact cell permutations",
        H("One-copy completely positive branches for exact cell permutations"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("completely-positive-cell-permutation"),
                DeclarationHandle.Create(Owner + ".completely_positive_monomial"),
                H("Scaled monomial conjugation for a successful physical readout permutation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a completely positive map on matrices in a finite nonempty basis and one ordered-cell permutation. The output has trace at most one on each density and preserves the squared-modulus readout under this permutation exactly when the map has the following form. The diagonal slots determine one basis permutation, and every off-diagonal cell goes to one direction of the corresponding unordered edge.")),
                    Paragraph(Text("There is a single probability p in (0,1] and one unit complex phase for each input label. The map acts on every matrix as p times conjugation by the monomial unitary sending each basis vector to its image label with the corresponding phase. The output trace on each density is p, so a trace-preserving branch has p equal to one.")),
                    Paragraph(Text("An exact readout has a nonzero cell, so the positive output has strictly positive trace. A Kraus representation and the basis probes force each column to its output ray. Balanced-pair probes fix the Gram entry moduli, and complex Cauchy–Schwarz gives one unit phase per ray. Conversely, monomial conjugation preserves purity and permutes entry moduli. Positive rescaling preserves the normalized readout."))),
                DescribeRole.Theorem))));
}
