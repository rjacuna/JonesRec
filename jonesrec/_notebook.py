"""Optional Sage base class for native rich-display dispatch.

Sage's display manager only calls ``_rich_repr_`` on SageObject instances.
Plain IPython uses the usual MIME representation methods instead.
"""
try:
    from sage.structure.sage_object import SageObject as NotebookObject
except ImportError:
    class NotebookObject:
        pass
