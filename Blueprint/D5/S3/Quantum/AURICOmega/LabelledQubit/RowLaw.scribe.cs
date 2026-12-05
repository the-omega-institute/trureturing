using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class RowLawDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Independent uniform four-valued innovations give the three-row path law, its finite-prefix probabilities, and simultaneous uniform empirical frequencies.",
        H("Law and empirical frequencies of the acting rows"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("row-law"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw"),
                H("The acting-row law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For each prescribed previous row, push forward the independent uniform four-valued innovation law to the " +
                        "stream of acting rows. One innovation keeps the previous row and the other three reset to their respective " +
                        "rows. Coordinate zero records the first acting row after the prescribed previous row."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("row-law-probability"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.instIsProbabilityMeasureForallNatRowRowLaw"),
                H("The acting-row law is a probability measure"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every prescribed previous row, the measure on acting-row streams has total mass one. The innovation " +
                        "product is a probability measure and the acting-row map is measurable."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("row-before"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowBefore"),
                H("The row preceding a beat"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a prescribed previous row and an acting-row stream, the row before beat zero is the prescribed row. " +
                        "The row before beat n + 1 is acting-row coordinate n."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("row-law-next"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw_next"),
                H("One-step law against each prefix test"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix any prescribed previous row, target row, and natural time n. For any real-valued function g on " +
                        "length-n row prefixes, integrating g of the prefix times the indicator that coordinate n is the target " +
                        "equals integrating g of the prefix times the transition weight from the row before beat n to the target. " +
                        "Both integrals are over the acting-row law for the prescribed row."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("row-law-prefix"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw_prefix"),
                H("Probabilities of finite words"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For any prescribed previous row, any row stream w, and any natural length n, the real measure of the paths " +
                        "whose first n coordinates equal w is the product of the transition weights for those n coordinates. Each " +
                        "factor uses the row before that beat in w, starting with the prescribed previous row. This gives one for " +
                        "the empty prefix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("row-frequency"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowFrequency"),
                H("Empirical row frequency"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For any row stream, target row and natural n, count the matching rows among the first n acting rows and " +
                        "divide the real-valued count by n. At n = 0 the value is zero under Lean's real division."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("row-frequency-eq-sum"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowFrequency_eq_sum"),
                H("Frequency as an indicator average"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For any stream, target and natural n, the empirical frequency equals the sum of the matching-row " +
                        "indicators over the first n coordinates divided by n."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("row-law-ae-frequency"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw_ae_frequency"),
                H("Uniform empirical frequencies almost surely"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every prescribed previous row, on one event of full measure under its acting-row law, the empirical " +
                        "frequencies of all three target rows tend to one third.")),
                    Paragraph(Text("Centering each row indicator by its one-step probability gives orthogonal increments. The second-moment " +
                        "estimate yields convergence along square times, and the bounded increments extend it to all times."))),
                DescribeRole.Theorem))));
}
