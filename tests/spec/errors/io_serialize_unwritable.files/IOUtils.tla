---- MODULE IOUtils ----
\* CommunityModules' IOUtils' IOSerialize and IODeserialize, which TLC
\* implements in Java, as Manyan does.
IOSerialize(val, absoluteFilename, compress) == TRUE
IODeserialize(absoluteFilename, compressed) == CHOOSE val : TRUE
====
